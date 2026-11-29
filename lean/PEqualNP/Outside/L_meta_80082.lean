import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80082_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [23, 8]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_80082_aux

theorem PEqualNP.Outside.L_meta_80082 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58063363597 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80082_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80082_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
