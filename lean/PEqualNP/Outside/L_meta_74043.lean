import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74043_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [7, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.and, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74043_aux

theorem PEqualNP.Outside.L_meta_74043 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922479 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74043_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74043_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
