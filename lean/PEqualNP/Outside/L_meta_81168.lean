import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81168_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [19, 24]⟩, ⟨.and, [23, 25]⟩, ⟨.and, [11, 20]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_81168_aux

theorem PEqualNP.Outside.L_meta_81168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23156999392 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81168_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81168_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
