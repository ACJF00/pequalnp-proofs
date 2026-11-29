import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73807_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_73807_aux

theorem PEqualNP.Outside.L_meta_73807 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922575 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73807_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73807_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
