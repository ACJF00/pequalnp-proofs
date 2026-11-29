import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74643_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_74643_aux

theorem PEqualNP.Outside.L_meta_74643 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414637 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74643_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74643_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
