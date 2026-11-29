import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71122_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_71122_aux

theorem PEqualNP.Outside.L_meta_71122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20881267239 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71122_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71122_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
