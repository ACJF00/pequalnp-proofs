import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70270_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70270_aux

theorem PEqualNP.Outside.L_meta_70270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950659 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70270_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70270_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
