import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80818_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [25, 21]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80818_aux

theorem PEqualNP.Outside.L_meta_80818 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33375265782 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80818_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80818_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
