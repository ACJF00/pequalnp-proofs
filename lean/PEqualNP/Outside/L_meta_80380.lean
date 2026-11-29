import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80380_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80380_aux

theorem PEqualNP.Outside.L_meta_80380 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7240516300 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80380_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80380_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
