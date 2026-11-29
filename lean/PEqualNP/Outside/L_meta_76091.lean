import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76091_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 7]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_76091_aux

theorem PEqualNP.Outside.L_meta_76091 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37055024039 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76091_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76091_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
