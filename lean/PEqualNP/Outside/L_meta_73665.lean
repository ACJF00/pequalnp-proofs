import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73665_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_73665_aux

theorem PEqualNP.Outside.L_meta_73665 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873902 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73665_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73665_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
