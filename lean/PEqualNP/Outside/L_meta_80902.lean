import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80902_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80902_aux

theorem PEqualNP.Outside.L_meta_80902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49643490962 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80902_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80902_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
