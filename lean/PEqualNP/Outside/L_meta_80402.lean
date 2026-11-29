import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80402_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [3, 24]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80402_aux

theorem PEqualNP.Outside.L_meta_80402 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38753597283 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80402_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80402_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
