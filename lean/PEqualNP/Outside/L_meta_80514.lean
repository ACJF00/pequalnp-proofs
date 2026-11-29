import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80514_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [1, 20]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 22]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80514_aux

theorem PEqualNP.Outside.L_meta_80514 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45548602566 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80514_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80514_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
