import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69642_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 24]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_69642_aux

theorem PEqualNP.Outside.L_meta_69642 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56612825219 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69642_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69642_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
