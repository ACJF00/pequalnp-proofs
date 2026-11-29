import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73593_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_73593_aux

theorem PEqualNP.Outside.L_meta_73593 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755687 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73593_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73593_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
