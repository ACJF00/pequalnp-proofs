import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80638_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [17, 22]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_80638_aux

theorem PEqualNP.Outside.L_meta_80638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20684967318 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80638_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80638_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
