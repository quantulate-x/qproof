import Lake
open Lake DSL

package «quantulate-x-qproof» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib QProof
