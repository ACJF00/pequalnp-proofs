import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75281_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 16]⟩, ⟨.not, [15]⟩, ⟨.not, [8]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75281_aux

theorem PEqualNP.Outside.L_meta_75281 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275239 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75281_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75281_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
