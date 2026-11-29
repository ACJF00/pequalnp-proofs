import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74505_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74505_aux

theorem PEqualNP.Outside.L_meta_74505 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080815 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74505_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74505_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
