import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76361_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [3, 18]⟩, ⟨.or, [2, 19]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 20]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [7, 21]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [23, 27]⟩, ⟨.or, [26, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_76361_aux

theorem PEqualNP.Outside.L_meta_76361 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57086972492 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76361_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76361_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
