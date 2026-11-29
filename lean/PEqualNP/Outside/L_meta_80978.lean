import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80978_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_80978_aux

theorem PEqualNP.Outside.L_meta_80978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 185888983 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80978_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80978_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
