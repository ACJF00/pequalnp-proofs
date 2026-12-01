import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116030_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116030_aux

theorem PEqualNP.Outside.L_meta_116030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235747 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116030_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116030_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
