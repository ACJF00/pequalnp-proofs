import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74313_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_74313_aux

theorem PEqualNP.Outside.L_meta_74313 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317487 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74313_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74313_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
