import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73545_aux

def circ : Circuit :=
  ⟨[⟨.not, [7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_73545_aux

theorem PEqualNP.Outside.L_meta_73545 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755563 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73545_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73545_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
