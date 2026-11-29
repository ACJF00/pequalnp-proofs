import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76534_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 21]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_76534_aux

theorem PEqualNP.Outside.L_meta_76534 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14496339471 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76534_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76534_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
