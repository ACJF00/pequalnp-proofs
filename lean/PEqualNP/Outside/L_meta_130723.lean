import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_130723_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_130723_aux

theorem PEqualNP.Outside.L_meta_130723 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106219 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130723_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_130723_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
