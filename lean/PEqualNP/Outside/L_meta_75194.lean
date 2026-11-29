import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75194_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75194_aux

theorem PEqualNP.Outside.L_meta_75194 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142179 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75194_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75194_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
