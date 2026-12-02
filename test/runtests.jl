using Test
using FiniteKernels
using Random

@testset "FiniteKernels" begin
    include("test_spaces.jl")
    include("test_kernels.jl")
    include("test_laws.jl")
    include("test_errors.jl")
    include("test_resilience.jl")
    include("test_docstrings.jl")
    include("test_aqua.jl")
    include("test_jet.jl")
end
