import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76468_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 21]⟩, ⟨.and, [17, 22]⟩, ⟨.or, [0, 20]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [14, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_76468_aux

theorem PEqualNP.Outside.L_meta_76468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17470979775 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76468_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76468_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
