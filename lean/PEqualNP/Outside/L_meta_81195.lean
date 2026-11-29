import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81195_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [23, 24]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [25, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_81195_aux

theorem PEqualNP.Outside.L_meta_81195 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81195_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81195_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
