import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80640_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [22, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80640_aux

theorem PEqualNP.Outside.L_meta_80640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40296295547 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80640_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80640_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
