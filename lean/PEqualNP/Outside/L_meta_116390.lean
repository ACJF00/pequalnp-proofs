import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116390_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [7, 17]⟩, ⟨.and, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_116390_aux

theorem PEqualNP.Outside.L_meta_116390 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127011 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116390_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116390_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
