import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69662_aux

def circ : Circuit :=
  ⟨[⟨.or, [9, 10]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [25, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [4, 27]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [5, 29]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [31, 19]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 28]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_69662_aux

theorem PEqualNP.Outside.L_meta_69662 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14956653912 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69662_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69662_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
