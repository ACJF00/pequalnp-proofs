import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74333_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_74333_aux

theorem PEqualNP.Outside.L_meta_74333 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32674915 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74333_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74333_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
