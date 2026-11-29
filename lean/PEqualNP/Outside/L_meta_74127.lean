import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74127_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74127_aux

theorem PEqualNP.Outside.L_meta_74127 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983785 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74127_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74127_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
