import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80732_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [25, 18]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [27, 28]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_80732_aux

theorem PEqualNP.Outside.L_meta_80732 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21257772020 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80732_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80732_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
