import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76135_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 8]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 25]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [27, 5]⟩, ⟨.and, [28, 6]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_76135_aux

theorem PEqualNP.Outside.L_meta_76135 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 25 ∧ PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65895385816 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76135_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76135_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
