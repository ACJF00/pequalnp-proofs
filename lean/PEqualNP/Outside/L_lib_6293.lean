import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6293_aux

def C : List (Fin 6 → Fin 3) :=
  [![0,0,1,2,1,0], ![0,1,1,2,0,0], ![0,1,2,2,1,1], ![0,2,0,0,1,0], ![0,2,1,0,0,0],
   ![1,0,0,0,2,1], ![1,0,1,2,1,1], ![1,1,1,2,1,0], ![1,1,2,1,0,1], ![1,2,1,0,1,0],
   ![2,0,0,1,0,1], ![2,1,1,0,0,2], ![2,2,0,0,0,0]]

def cd (a b c d e f : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
  (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0)

theorem key : ∀ a b c d e f : Bool,
    (Nat.testBit ((2427797727 : Nat) + (1684442050 : Nat) * 4294967296) (cd a b c d e f) = true ↔
      ∃ cube ∈ C, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨
        cube i = (if (![a,b,c,d,e,f] : Fin 6 → Bool) i then 1 else 0)) := by
  decide

end PEqualNP.Outside.L_lib_6293_aux

open PEqualNP.Outside.L_lib_6293_aux in
theorem PEqualNP.Outside.L_lib_6293 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2427797727 : Nat) + (1684442050 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨C.toFinset, le_trans (List.toFinset_card_le _) (by decide), ?_⟩
  intro x
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i; fin_cases i <;> rfl
  have hc : code x = cd (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [code, cd, Fin.sum_univ_six]
    simp
  have h := key (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [hx] at h
  rw [hc, h]
  simp only [List.mem_toFinset]
