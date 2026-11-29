import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73517_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [21, 15]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_73517_aux

theorem PEqualNP.Outside.L_meta_73517 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620196 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73517_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73517_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
