import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74571_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74571_aux

theorem PEqualNP.Outside.L_meta_74571 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74571_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74571_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
