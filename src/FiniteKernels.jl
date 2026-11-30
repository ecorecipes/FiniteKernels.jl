"""
    FiniteKernels

Finite state spaces and stochastic kernels (conditional probability tables): the
numerical base of the ecorecipes Bayesian-network ecosystem.

[`FiniteAxis`](@ref) and [`FiniteSpace`](@ref) represent labelled finite product
spaces, [`FiniteKernel`](@ref) is a normalised conditional probability table, and
the wiring operations are [`compose_kernel`](@ref), [`tensor_kernel`](@ref),
[`identity_kernel`](@ref), [`copy_kernel`](@ref), [`discard_kernel`](@ref) and
[`swap_kernel`](@ref).

An endokernel `X → X` is a Markov chain, and ResilienceCore.jl's metrics for Markov
chains (`resilience`, `stationary_distribution`, `mixing_time`, and
`linearise` to its `MarkovKernel`) accept one directly. ResilienceCore is
the one ecosystem dependency; it is light (`LinearAlgebra`, `Random` and
StructuredPopulationCore).

Axis convention: a kernel `X → Y` stores its table with the **output
axes first, then the input axes**, `size(table) == (size(Y)..., size(X)...)`, and
is normalised over the output axes for every input index. User-facing conditional
probability tables use the parents-first / child-last layout; [`cpt`](@ref) is
the single documented conversion between the two.

The algebraic laws these operations satisfy (identity, associativity, interchange,
copy/discard coherence, and preservation of normalisation) are checked numerically
in `test/test_laws.jl` and proved for an exact finite model in `proofs/`.

Part of the ecorecipes Bayesian-network ecosystem.
"""
module FiniteKernels

using LinearAlgebra: I
using Random: AbstractRNG, default_rng

import LinearAlgebra: normalize
# `state` is ResilienceCore's function, extended here with the methods for distributions,
# so that loading both packages gives one `state` rather than an ambiguous name (ADR 0029).
import ResilienceCore: state
using ResilienceCore: ResilienceCore, MarkovKernel

# Spaces
export FiniteAxis, FiniteSpace, factors, labels, axis_names, state_index, joint_states,
       tensor_space
# Kernels
export DEFAULT_ATOL
export FiniteKernel, is_normalized, is_stochastic, normalize, assert_normalized,
       kernel_matrix, probability, cpt, state, point_mass, dirac, uniform, deterministic,
       random_kernel
# Composition and utilities (SPEC section 3.2 names)
export compose_kernel, tensor_kernel, identity_kernel, copy_kernel, discard_kernel,
       swap_kernel, marginal, apply, invert_kernel
# Exceptions (ADR 0013): the root and the five concrete types under it
export FiniteKernelsError, InvalidAxisError, KernelShapeError, KernelEntryError,
       KernelNormalizationError, SpaceMismatchError

include("spaces.jl")
include("errors.jl")  # after spaces.jl: SpaceMismatchError has FiniteSpace fields
include("kernels.jl")
include("composition.jl")
include("copy_discard.jl")
include("show.jl")
include("resilience.jl")  # methods of ResilienceCore's functions (ADR 0029)

end # module
