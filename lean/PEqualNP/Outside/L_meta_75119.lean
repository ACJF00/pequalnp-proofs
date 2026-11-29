import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75119_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [18]⟩], 20⟩

end PEqualNP.Outside.L_meta_75119_aux

theorem PEqualNP.Outside.L_meta_75119 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012963 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75119_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75119_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
