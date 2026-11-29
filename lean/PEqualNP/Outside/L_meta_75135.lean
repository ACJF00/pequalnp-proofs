import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75135_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_75135_aux

theorem PEqualNP.Outside.L_meta_75135 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072291 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75135_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75135_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
