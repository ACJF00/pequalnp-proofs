import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80492_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [26, 9]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80492_aux

theorem PEqualNP.Outside.L_meta_80492 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50693718715 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80492_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80492_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
