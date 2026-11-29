import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_72216_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [22, 16]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_72216_aux

theorem PEqualNP.Outside.L_meta_72216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658241 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72216_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_72216_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
