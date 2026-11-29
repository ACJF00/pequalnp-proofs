import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76402_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_76402_aux

theorem PEqualNP.Outside.L_meta_76402 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40282295109 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76402_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76402_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
