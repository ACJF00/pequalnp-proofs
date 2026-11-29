import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80692_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80692_aux

theorem PEqualNP.Outside.L_meta_80692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46964243935 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80692_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80692_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
