import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74371_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74371_aux

theorem PEqualNP.Outside.L_meta_74371 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808163 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74371_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74371_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
