import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116076_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_116076_aux

theorem PEqualNP.Outside.L_meta_116076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046755 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116076_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116076_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
