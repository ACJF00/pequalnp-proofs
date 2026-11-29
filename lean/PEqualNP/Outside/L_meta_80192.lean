import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80192_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80192_aux

theorem PEqualNP.Outside.L_meta_80192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11968424409 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80192_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80192_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
