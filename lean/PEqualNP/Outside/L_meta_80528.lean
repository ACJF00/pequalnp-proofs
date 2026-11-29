import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80528_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80528_aux

theorem PEqualNP.Outside.L_meta_80528 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59366894028 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80528_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80528_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
