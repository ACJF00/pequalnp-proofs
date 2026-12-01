import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120190_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120190_aux

theorem PEqualNP.Outside.L_meta_120190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362372 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120190_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120190_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
