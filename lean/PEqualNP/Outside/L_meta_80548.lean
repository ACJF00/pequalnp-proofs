import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80548_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [27, 10]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80548_aux

theorem PEqualNP.Outside.L_meta_80548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27174815135 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80548_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80548_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
