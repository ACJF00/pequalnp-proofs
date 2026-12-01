import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116382_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [14, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_116382_aux

theorem PEqualNP.Outside.L_meta_116382 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126946 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116382_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116382_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
