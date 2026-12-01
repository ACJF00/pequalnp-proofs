import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120092_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120092_aux

theorem PEqualNP.Outside.L_meta_120092 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397250 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120092_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120092_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
