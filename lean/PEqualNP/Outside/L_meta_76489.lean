import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76489_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [7, 18]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [1, 20]⟩, ⟨.or, [16, 22]⟩, ⟨.and, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_76489_aux

theorem PEqualNP.Outside.L_meta_76489 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61386427976 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76489_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76489_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
