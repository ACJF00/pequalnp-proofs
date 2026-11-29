import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75140_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [14, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_75140_aux

theorem PEqualNP.Outside.L_meta_75140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072359 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75140_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75140_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
