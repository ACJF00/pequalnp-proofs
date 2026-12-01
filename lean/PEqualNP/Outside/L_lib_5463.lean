import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5463 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3627717062 : Nat) + (2122700150 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨[![0,0,1,2,1,0], ![0,0,2,1,0,2], ![0,1,2,0,0,2], ![0,1,2,1,2,1], ![0,2,0,0,1,1], ![1,0,0,0,0,2], ![1,0,2,0,1,0], ![1,1,0,2,1,0], ![1,1,1,0,0,0], ![1,1,1,0,1,1], ![1,1,1,1,0,2], ![1,2,0,1,1,1], ![2,0,1,0,0,1], ![2,0,1,1,1,1], ![2,1,1,1,1,0]].toFinset, List.toFinset_card_le _, ?_⟩
  decide
