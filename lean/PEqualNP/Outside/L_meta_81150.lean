import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81150_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81150_aux

theorem PEqualNP.Outside.L_meta_81150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37761261647 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81150_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81150_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
