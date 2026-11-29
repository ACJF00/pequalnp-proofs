import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70482_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70482_aux

theorem PEqualNP.Outside.L_meta_70482 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096388 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70482_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70482_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
