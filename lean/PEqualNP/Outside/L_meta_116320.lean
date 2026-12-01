import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116320_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_116320_aux

theorem PEqualNP.Outside.L_meta_116320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17315175 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116320_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116320_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
