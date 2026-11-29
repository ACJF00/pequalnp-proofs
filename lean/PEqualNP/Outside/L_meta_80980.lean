import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80980_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80980_aux

theorem PEqualNP.Outside.L_meta_80980 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21523912531 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80980_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80980_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
