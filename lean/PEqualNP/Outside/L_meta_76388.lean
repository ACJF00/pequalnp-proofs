import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76388_aux

def circ : Circuit :=
  ⟨[⟨.or, [9, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_76388_aux

theorem PEqualNP.Outside.L_meta_76388 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48550118696 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76388_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76388_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
