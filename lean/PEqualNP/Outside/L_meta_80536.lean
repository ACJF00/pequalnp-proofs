import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80536_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80536_aux

theorem PEqualNP.Outside.L_meta_80536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46636121104 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80536_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80536_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
