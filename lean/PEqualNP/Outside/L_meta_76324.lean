import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76324_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [19, 10]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [24, 3]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76324_aux

theorem PEqualNP.Outside.L_meta_76324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38719412395 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76324_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76324_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
