import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80180_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [24, 10]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_80180_aux

theorem PEqualNP.Outside.L_meta_80180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38547847391 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80180_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80180_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
