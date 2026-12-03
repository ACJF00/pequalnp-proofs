import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134429_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

theorem tab : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    C0.eval (List.ofFn ![a0, a1, a2, a3, a4, a5]) = (3062175398356502728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![a0, a1, a2, a3, a4, a5]) := by
  decide +kernel

theorem vec_eq (x : Fin 6 → Bool) : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
  funext t
  fin_cases t <;> rfl

theorem main : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3062175398356502728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨C0, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by simp, by simp⟩
  · decide
  · intro x
    have h := tab (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rwa [vec_eq x] at h

end PEqualNP.Outside.L_meta_134429_aux

theorem PEqualNP.Outside.L_meta_134429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3062175398356502728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Outside.L_meta_134429_aux.main
