import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74329_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [4, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_74329_aux

theorem PEqualNP.Outside.L_meta_74329 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672865 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74329_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74329_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
