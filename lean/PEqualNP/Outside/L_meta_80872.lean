import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80872_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [6, 18]⟩, ⟨.and, [14, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_80872_aux

theorem PEqualNP.Outside.L_meta_80872 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8264911623 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80872_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80872_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
