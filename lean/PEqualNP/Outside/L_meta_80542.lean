import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80542_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [24, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80542_aux

theorem PEqualNP.Outside.L_meta_80542 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62906741211 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80542_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80542_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
