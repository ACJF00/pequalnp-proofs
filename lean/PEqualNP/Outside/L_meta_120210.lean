import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120210_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120210_aux

theorem PEqualNP.Outside.L_meta_120210 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421863 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120210_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120210_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
