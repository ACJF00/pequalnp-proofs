import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70515_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_70515_aux

theorem PEqualNP.Outside.L_meta_70515 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166119 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70515_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70515_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
