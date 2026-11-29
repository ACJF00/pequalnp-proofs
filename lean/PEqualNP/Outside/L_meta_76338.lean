import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76338_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [17, 9]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [21, 15]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_76338_aux

theorem PEqualNP.Outside.L_meta_76338 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2696075776 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76338_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76338_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
