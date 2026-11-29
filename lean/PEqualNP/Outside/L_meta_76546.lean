import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76546_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_76546_aux

theorem PEqualNP.Outside.L_meta_76546 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41961547704 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76546_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76546_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
