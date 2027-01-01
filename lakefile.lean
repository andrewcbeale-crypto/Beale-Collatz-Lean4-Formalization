import Lake
open Lake DSL

package «beale-collatz» where
  version := v!"1.0.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.28.0"

@[default_target]

@[default_target]
lean_lib «BealeCollatz»

@[default_target]

require lean4checker from git
  "https://github.com/leanprover/lean4checker.git" @ "v4.28.0"
