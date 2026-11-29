import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76426_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [21, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [23, 18]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_76426_aux

theorem PEqualNP.Outside.L_meta_76426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48326605569 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76426_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76426_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
