import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80924_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [2, 22]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [25, 10]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80924_aux

theorem PEqualNP.Outside.L_meta_80924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35938326502 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80924_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80924_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
