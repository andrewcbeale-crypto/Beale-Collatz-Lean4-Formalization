import Lake
open Lake DSL

package «beale-collatz» where
  version := v!"1.0.0"

require mathlib from git
  "https://github.com" @ "v4.28.0"

@[default_target]
lean_lib «BealeCollatz»

require lean4checker from git
  "https://github.com" @ "v4.28.0"
