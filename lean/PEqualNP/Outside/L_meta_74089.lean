import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74089_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74089_aux

theorem PEqualNP.Outside.L_meta_74089 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983457 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74089_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74089_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
