import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81080_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_81080_aux

theorem PEqualNP.Outside.L_meta_81080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3410600250 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81080_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81080_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
