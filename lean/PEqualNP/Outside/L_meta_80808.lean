import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80808_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_80808_aux

theorem PEqualNP.Outside.L_meta_80808 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44159871309 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80808_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80808_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
