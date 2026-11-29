import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75043_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75043_aux

theorem PEqualNP.Outside.L_meta_75043 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873569 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75043_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75043_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
