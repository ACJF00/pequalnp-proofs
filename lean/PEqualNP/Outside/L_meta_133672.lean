import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133672_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 17]⟩, ⟨.not, [19]⟩, ⟨.and, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133672_aux

theorem PEqualNP.Outside.L_meta_133672 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495783 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133672_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133672_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
