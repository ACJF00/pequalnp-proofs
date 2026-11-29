import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74653_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74653_aux

theorem PEqualNP.Outside.L_meta_74653 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33529059 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74653_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74653_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
