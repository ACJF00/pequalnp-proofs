import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74407_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [14, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74407_aux

theorem PEqualNP.Outside.L_meta_74407 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943329 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74407_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74407_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
