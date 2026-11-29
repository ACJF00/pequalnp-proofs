import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75238_aux

def circ : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_75238_aux

theorem PEqualNP.Outside.L_meta_75238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148333 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75238_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75238_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
