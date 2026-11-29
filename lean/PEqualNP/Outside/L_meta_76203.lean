import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76203_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [2, 21]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [4, 23]⟩, ⟨.or, [20, 26]⟩, ⟨.and, [25, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_76203_aux

theorem PEqualNP.Outside.L_meta_76203 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76203_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76203_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
