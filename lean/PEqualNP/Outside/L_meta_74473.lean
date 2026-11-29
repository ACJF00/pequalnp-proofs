import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74473_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74473_aux

theorem PEqualNP.Outside.L_meta_74473 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072355 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74473_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74473_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
