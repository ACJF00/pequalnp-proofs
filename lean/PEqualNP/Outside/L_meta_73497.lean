import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73497_aux

def circ : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.not, [16]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_73497_aux

theorem PEqualNP.Outside.L_meta_73497 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690151 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73497_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73497_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
