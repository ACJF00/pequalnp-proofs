import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80832_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [19, 24]⟩, ⟨.or, [22, 25]⟩, ⟨.and, [23, 26]⟩, ⟨.or, [6, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80832_aux

theorem PEqualNP.Outside.L_meta_80832 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63415170497 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80832_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80832_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
