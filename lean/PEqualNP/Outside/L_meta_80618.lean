import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80618_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [25, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [27, 19]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80618_aux

theorem PEqualNP.Outside.L_meta_80618 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50884961893 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80618_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80618_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
