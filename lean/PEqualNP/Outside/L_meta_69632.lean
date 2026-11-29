import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69632_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [21, 6]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_69632_aux

theorem PEqualNP.Outside.L_meta_69632 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41752265793 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69632_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69632_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
