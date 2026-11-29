import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75298_aux

def circ : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [14, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_75298_aux

theorem PEqualNP.Outside.L_meta_75298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275375 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75298_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75298_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
