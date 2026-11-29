import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80690_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [27, 18]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80690_aux

theorem PEqualNP.Outside.L_meta_80690 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16057857558 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80690_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80690_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
