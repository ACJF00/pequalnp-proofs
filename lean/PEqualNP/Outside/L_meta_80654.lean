import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80654_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 8]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80654_aux

theorem PEqualNP.Outside.L_meta_80654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22518020475 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80654_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80654_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
