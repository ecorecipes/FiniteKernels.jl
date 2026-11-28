# Sequential composition, tensor product and identities of finite kernels.
# These functions carry the implementations; `MarkovCategories.jl` binds the
# Catlab generic functions (`compose`, `otimes`, `id`, ...) to them with an
# `@instance` of `ThMarkovCategory`.

"""
    compose_kernel(k::FiniteKernel, l::FiniteKernel, ms::FiniteKernel...) -> FiniteKernel

Sequential composition `X → Z` of `k : X → Y` and `l : Y → Z`, in diagrammatic
order (first `k`, then `l`): `(l ∘ k)(z | x) = Σ_y l(z | y) k(y | x)`.
Computed as the matrix product `kernel_matrix(l) * kernel_matrix(k)` and
reshaped back to the internal layout. Further kernels are folded on from the
left. Throws [`SpaceMismatchError`](@ref) unless `k.codom == l.dom`. Available
as `compose(k, l)` and `k ⋅ l` once `MarkovCategories.jl` is loaded.
"""
function compose_kernel(k::FiniteKernel, l::FiniteKernel)
    k.codom == l.dom || throw(SpaceMismatchError(:compose, k.codom, l.dom))
    M = kernel_matrix(l) * kernel_matrix(k)
    return _kernel(k.dom, l.codom, reshape(M, (size(l.codom)..., size(k.dom)...)))
end
function compose_kernel(k::FiniteKernel, l::FiniteKernel, m::FiniteKernel,
                        ms::FiniteKernel...)
    return compose_kernel(compose_kernel(k, l), m, ms...)
end

"""
    tensor_kernel(k::FiniteKernel, l::FiniteKernel, ms::FiniteKernel...) -> FiniteKernel

Parallel composition
`tensor_space(k.dom, l.dom) → tensor_space(k.codom, l.codom)`:
`(k ⊗ l)(y1, y2 | x1, x2) = k(y1 | x1) l(y2 | x2)`. The outer product of the two
tables is formed by broadcasting them against each other after reshaping, which
gives the axis order `(codom(k)..., codom(l)..., dom(k)..., dom(l)...)` directly,
with no `permutedims`. Further kernels are folded on from the left. Available as
`otimes(k, l)` and `k ⊗ l` once `MarkovCategories.jl` is loaded.
"""
function tensor_kernel(k::FiniteKernel{T}, l::FiniteKernel{S}) where {T,S}
    ck, dk = size(k.codom), size(k.dom)
    cl, dl = size(l.codom), size(l.dom)
    ones_(n) = ntuple(_ -> 1, n)
    A = reshape(k.table, (ck..., ones_(length(cl))..., dk..., ones_(length(dl))...))
    B = reshape(l.table, (ones_(length(ck))..., cl..., ones_(length(dk))..., dl...))
    # The rank of the reshaped tables is runtime data; asserting the element type
    # keeps it in the inferred return type (the rank cannot be). Broadcasting into an
    # allocated array keeps the result an array when both tables are zero-dimensional
    # (two kernels `I → I`), where `A .* B` alone would be a scalar.
    R = promote_type(T, S)
    table = similar(A, R, Base.Broadcast.broadcast_shape(size(A), size(B)))::Array{R}
    table .= A .* B
    return _kernel(tensor_space(k.dom, l.dom), tensor_space(k.codom, l.codom), table)
end
function tensor_kernel(k::FiniteKernel, l::FiniteKernel, m::FiniteKernel,
                       ms::FiniteKernel...)
    return tensor_kernel(tensor_kernel(k, l), m, ms...)
end

"""
    identity_kernel([T=Float64], X::FiniteSpace) -> FiniteKernel

The identity kernel `X → X`, the diagonal of ones of element type `T`; `id(X)` once
`MarkovCategories.jl` is loaded.
"""
function identity_kernel(::Type{T}, X::FiniteSpace) where {T<:Real}
    n = length(X)
    return _kernel(X, X, reshape(Matrix{T}(I, n, n), (size(X)..., size(X)...)))
end
identity_kernel(X::FiniteSpace) = identity_kernel(Float64, X)

"""
    marginal(k::FiniteKernel, keep) -> FiniteKernel

Marginalise the codomain of `k` onto the output axes listed in `keep` (axis
positions, in the order they should appear in the result), summing out the
others. `keep` may also be a single position or a single axis name (which must
be unique among the output axes).
"""
function marginal(k::FiniteKernel, keep::AbstractVector{<:Integer})
    nc = ndims(k.codom)
    all(i -> 1 <= i <= nc, keep) ||
        throw(ArgumentError("marginal: output axis positions $keep out of range 1:$nc"))
    allunique(keep) || throw(ArgumentError("marginal: output axis positions $keep repeat"))
    drop = setdiff(1:nc, keep)
    t = isempty(drop) ? k.table : dropdims(sum(k.table; dims=Tuple(drop)); dims=Tuple(drop))
    # After dropping, the surviving output axes are sorted(keep); permute to `keep` order.
    rank = invperm(sortperm(keep))
    m = length(keep)
    perm = (rank..., ntuple(i -> m + i, ndims(t) - m)...)
    return _kernel(k.dom, FiniteSpace(k.codom.axes[keep]), permutedims(t, perm))
end
marginal(k::FiniteKernel, keep::Integer) = marginal(k, [keep])
function marginal(k::FiniteKernel, name::Symbol)
    idx = findall(a -> a.name == name, k.codom.axes)
    length(idx) == 1 ||
        throw(ArgumentError("marginal: output axis $(repr(name)) must occur exactly once, found $(length(idx))"))
    return marginal(k, idx)
end

"""
    apply(k::FiniteKernel, x::FiniteKernel) -> FiniteKernel

Push a state `x : I → X` forward through `k : X → Y`; equals
`compose_kernel(x, k)`.
Throws [`SpaceMismatchError`](@ref) if `x` is not a state.
"""
function apply(k::FiniteKernel, x::FiniteKernel)
    isempty(x.dom) || throw(SpaceMismatchError(:apply, FiniteSpace(), x.dom))
    return compose_kernel(x, k)
end

function _inversion_eltype(::Type{S}) where {S<:Real}
    S <: Rational && return S
    S <: Bool && return Rational{Int}
    S <: Integer && return Rational{promote_type(S, Int)}
    return float(S)
end

"""
    invert_kernel(prior::FiniteKernel, channel::FiniteKernel; atol=...) -> NamedTuple

Exact-preserving Bayesian inversion (disintegration) of `channel : X → Y` against a state
`prior : I → X`.

Returns a named tuple `(; evidence, joint, posteriors, inverse)`:

- `evidence::FiniteKernel`: the pushed-forward marginal `I → Y`, equal to
  `compose_kernel(prior, channel)`.
- `joint::FiniteKernel`: the joint state `I → X ⊗ Y` with entries `P(x, y) = P(y | x) P(x)`.
- `posteriors::Vector{Union{Nothing,FiniteKernel}}`: one posterior state `I → X` per joint
  state of `Y` (in `joint_states(Y)` order), or `nothing` for any signal of probability zero.
- `inverse::FiniteKernel`: the sub-stochastic inverse kernel `Y → X` whose column for each
  positive-probability signal `y` is `P(· | y)` and whose column for any zero-probability
  signal is identically zero (never throwing and never inventing a distribution).

When both inputs have integer or rational element types, all outputs preserve exact rational
arithmetic. Throws [`SpaceMismatchError`](@ref) if `prior` is not a state or if
`prior.codom != channel.dom`, and [`KernelEntryError`](@ref) if either table has a negative
(beyond `-atol`) or non-finite entry.
"""
function invert_kernel(prior::FiniteKernel{S1}, channel::FiniteKernel{S2};
                       atol::Real=promote_type(S1, S2) <: Union{Integer,Rational} ? 0 :
                                  DEFAULT_ATOL) where {S1,S2}
    isempty(prior.dom) ||
        throw(SpaceMismatchError(:invert_kernel, FiniteSpace(), prior.dom))
    prior.codom == channel.dom ||
        throw(SpaceMismatchError(:invert_kernel, prior.codom, channel.dom))
    bad_p = _bad_entry(prior, atol)
    if bad_p !== nothing
        i, v, reason = bad_p
        throw(KernelEntryError("entry of prior $(prior.dom) → $(prior.codom) $(reason)",
                               i, v))
    end
    bad_c = _bad_entry(channel, atol)
    if bad_c !== nothing
        i, v, reason = bad_c
        throw(KernelEntryError("entry of channel $(channel.dom) → $(channel.codom) $(reason)",
                               i, v))
    end
    X, Y = prior.codom, channel.codom
    T = _inversion_eltype(promote_type(S1, S2))
    nx, ny = length(X), length(Y)
    p = T[T(x) for x in vec(kernel_matrix(prior))]
    L = Matrix{T}(kernel_matrix(channel))
    # Joint matrix in (Y, X) order: J_yx[y, x] = L[y, x] * p[x]
    J_yx = Matrix{T}(undef, ny, nx)
    for x in 1:nx, y in 1:ny
        J_yx[y, x] = L[y, x] * p[x]
    end
    ev_vec = Vector{T}(undef, ny)
    for y in 1:ny
        s = zero(T)
        for x in 1:nx
            s += J_yx[y, x]
        end
        ev_vec[y] = s
    end
    # Joint state I → X ⊗ Y has shape (size(X)..., size(Y)...)
    J_xy = permutedims(J_yx)
    joint = _kernel(FiniteSpace(), tensor_space(X, Y),
                    reshape(J_xy, (size(X)..., size(Y)...)))
    evidence = _kernel(FiniteSpace(), Y, reshape(ev_vec, size(Y)))
    # Sub-stochastic inverse Y → X: shape (size(X)..., size(Y)...)
    inv_mat = zeros(T, nx, ny)
    NX = ndims(X)
    posteriors = Vector{Union{Nothing,FiniteKernel{T,NX}}}(undef, ny)
    for y in 1:ny
        m = ev_vec[y]
        if m <= zero(T)
            posteriors[y] = nothing
        else
            col = Vector{T}(undef, nx)
            for x in 1:nx
                v = J_yx[y, x] / m
                col[x] = v
                inv_mat[x, y] = v
            end
            posteriors[y] = _kernel(FiniteSpace(), X, reshape(col, size(X)))
        end
    end
    inverse = _kernel(Y, X, reshape(inv_mat, (size(X)..., size(Y)...)))
    return (; evidence, joint, posteriors, inverse)
end
