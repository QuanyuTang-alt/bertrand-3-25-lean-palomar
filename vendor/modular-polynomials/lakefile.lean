import Lake
open Lake DSL

package modular_polynomials where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`maxHeartbeats, (4000000 : Nat)⟩,
    ⟨`synthInstance.maxHeartbeats, (400000 : Nat)⟩,
    ⟨`backward.isDefEq.respectTransparency.types, false⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "9d581dfff2e41de989072ea63abf3daf69311520"

lean_lib P2M
lean_lib Definitions
lean_lib Theorems
