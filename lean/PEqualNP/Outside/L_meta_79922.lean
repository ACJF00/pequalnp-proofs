import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_79922_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [3, 19]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_79922_aux

theorem PEqualNP.Outside.L_meta_79922 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58091705249 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79922_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_79922_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
