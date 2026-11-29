import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74275_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74275_aux

theorem PEqualNP.Outside.L_meta_74275 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081068 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74275_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74275_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
