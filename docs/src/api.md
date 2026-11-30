# API Reference

```@docs
FiniteKernels
```

## Spaces

```@docs
FiniteAxis
FiniteSpace
factors
labels
axis_names
Base.names(::FiniteSpace)
Base.size(::FiniteSpace)
Base.length(::FiniteSpace)
Base.ndims(::FiniteSpace)
tensor_space
state_index
joint_states
```

## Kernels

```@docs
FiniteKernel
cpt
state(::FiniteSpace, ::AbstractArray{<:Real})
point_mass
uniform
deterministic
random_kernel
DEFAULT_ATOL
is_normalized
is_stochastic
assert_normalized
normalize
kernel_matrix
probability
Base.isapprox(::FiniteKernel, ::FiniteKernel)
```

## Operations on kernels

Operations for composing, tensoring, copying, discarding, swapping,
marginalising, applying, and inverting finite stochastic kernels.

```@docs
compose_kernel
tensor_kernel
identity_kernel
copy_kernel
discard_kernel
swap_kernel
marginal
apply
invert_kernel
```

## Markov chains and resilience

An endokernel `X → X` is a Markov chain. The functions below are ResilienceCore.jl's
(`using ResilienceCore`), with methods for a `FiniteKernel`. This package
exports no new names for them, and its [`state`](@ref) extends ResilienceCore's `state`,
so loading both packages leaves no ambiguous name.

```@docs
ResilienceCore.linearise(::FiniteKernel)
ResilienceCore.stationary_distribution(::FiniteKernel)
ResilienceCore.resilience(::FiniteKernel)
ResilienceCore.mixing_time(::FiniteKernel)
```

## Exceptions

Every exception the package defines subtypes the abstract root
[`FiniteKernelsError`](@ref). Invalid arguments and keywords raise
Base's `ArgumentError`, which is outside it.

```@docs
FiniteKernelsError
InvalidAxisError
KernelShapeError
KernelEntryError
KernelNormalizationError
SpaceMismatchError
```

## Internal

```@docs
FiniteKernels.label_index
```
