import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133688_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133688_aux

theorem PEqualNP.Outside.L_meta_133688 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561383 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133688_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133688_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
