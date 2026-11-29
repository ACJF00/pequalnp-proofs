import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73501_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73501_aux

theorem PEqualNP.Outside.L_meta_73501 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690155 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73501_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73501_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
