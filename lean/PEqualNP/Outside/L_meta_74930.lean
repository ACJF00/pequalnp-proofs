import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74930_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_74930_aux

theorem PEqualNP.Outside.L_meta_74930 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081071 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74930_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74930_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
