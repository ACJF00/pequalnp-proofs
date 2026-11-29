import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80704_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 7]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 20]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [17, 22]⟩, ⟨.and, [12, 23]⟩, ⟨.or, [19, 21]⟩, ⟨.and, [15, 23]⟩, ⟨.or, [24, 26]⟩, ⟨.or, [25, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80704_aux

theorem PEqualNP.Outside.L_meta_80704 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67818871443 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80704_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80704_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
