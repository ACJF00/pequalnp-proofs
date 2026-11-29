import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75306_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_75306_aux

theorem PEqualNP.Outside.L_meta_75306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33283567 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75306_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75306_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
