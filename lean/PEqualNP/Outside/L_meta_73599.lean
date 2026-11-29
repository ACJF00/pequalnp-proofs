import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73599_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73599_aux

theorem PEqualNP.Outside.L_meta_73599 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755692 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73599_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73599_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
