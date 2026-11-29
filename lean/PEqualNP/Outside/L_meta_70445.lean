import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70445_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70445_aux

theorem PEqualNP.Outside.L_meta_70445 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030918 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70445_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70445_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
