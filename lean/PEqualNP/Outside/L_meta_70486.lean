import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70486_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70486_aux

theorem PEqualNP.Outside.L_meta_70486 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096419 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70486_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70486_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
