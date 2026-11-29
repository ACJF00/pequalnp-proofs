import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76229_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 11]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_76229_aux

theorem PEqualNP.Outside.L_meta_76229 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 15 ∧ PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67970077234 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76229_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76229_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
