import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75123_aux

def circ : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [5, 14]⟩, ⟨.not, [18]⟩, ⟨.and, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75123_aux

theorem PEqualNP.Outside.L_meta_75123 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013031 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75123_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75123_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
