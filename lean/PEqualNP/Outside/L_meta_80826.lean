import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80826_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 7]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80826_aux

theorem PEqualNP.Outside.L_meta_80826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37171618296 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80826_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80826_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
