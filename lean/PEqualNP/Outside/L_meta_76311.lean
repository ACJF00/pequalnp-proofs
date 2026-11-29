import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76311_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [5, 21]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_76311_aux

theorem PEqualNP.Outside.L_meta_76311 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19933608385 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76311_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76311_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
