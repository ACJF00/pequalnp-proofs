import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75079_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [17, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_75079_aux

theorem PEqualNP.Outside.L_meta_75079 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33002595 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75079_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75079_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
