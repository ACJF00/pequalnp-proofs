import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80922_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [4, 24]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [27, 18]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80922_aux

theorem PEqualNP.Outside.L_meta_80922 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8442755396 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80922_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80922_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
