using JET
using FiniteKernels
using Test

@testset "JET static analysis" begin
    JET.test_package(FiniteKernels; target_modules = (FiniteKernels,), toplevel_logger = nothing)
end
