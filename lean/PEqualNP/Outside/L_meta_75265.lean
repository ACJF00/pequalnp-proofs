import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75265_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 17]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [12, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_75265_aux

theorem PEqualNP.Outside.L_meta_75265 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33214063 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75265_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75265_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
