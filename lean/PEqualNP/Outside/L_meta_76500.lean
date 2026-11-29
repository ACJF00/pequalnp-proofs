import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76500_aux

def circ : Circuit :=
  ⟨[⟨.or, [9, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [8, 18]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [3, 17]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 21]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [23, 26]⟩, ⟨.or, [20, 27]⟩, ⟨.or, [19, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_76500_aux

theorem PEqualNP.Outside.L_meta_76500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51483280388 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76500_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76500_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
