import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80810_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [2, 25]⟩, ⟨.and, [1, 23]⟩, ⟨.and, [21, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_80810_aux

theorem PEqualNP.Outside.L_meta_80810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51370703343 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80810_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80810_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
