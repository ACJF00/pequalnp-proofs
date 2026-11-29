import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74961_aux

def circ : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [16, 20]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.not, [24]⟩, ⟨.or, [5, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_74961_aux

theorem PEqualNP.Outside.L_meta_74961 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317479 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74961_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74961_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
