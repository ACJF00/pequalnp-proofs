import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75176_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_75176_aux

theorem PEqualNP.Outside.L_meta_75176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139939 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75176_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75176_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
