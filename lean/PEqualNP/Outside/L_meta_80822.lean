import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80822_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [4, 26]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80822_aux

theorem PEqualNP.Outside.L_meta_80822 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7324095934 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80822_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80822_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
