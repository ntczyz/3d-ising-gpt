import Lake
open Lake DSL

package ising3d

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.8.0"

lean_lib SizeFlow

lean_lib PerronSeam
lean_lib LowerDimensional
lean_lib TiltedVariational

lean_lib Ising148Pure
lean_lib Ising148All
