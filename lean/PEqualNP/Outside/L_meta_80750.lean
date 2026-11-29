import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80750_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [23, 24]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80750_aux

theorem PEqualNP.Outside.L_meta_80750 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53609772432 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80750_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80750_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
