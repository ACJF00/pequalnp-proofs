import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73579_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [13, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [15, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_73579_aux

theorem PEqualNP.Outside.L_meta_73579 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755627 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73579_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73579_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
