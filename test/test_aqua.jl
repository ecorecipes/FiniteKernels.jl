using Aqua
using FiniteKernels
using Test

@testset "Aqua.jl" begin
    Aqua.test_all(FiniteKernels)
end
