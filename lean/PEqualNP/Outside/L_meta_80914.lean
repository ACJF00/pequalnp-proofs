import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80914_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [21, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80914_aux

theorem PEqualNP.Outside.L_meta_80914 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63974496500 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80914_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80914_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
