import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80792_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [27, 10]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80792_aux

theorem PEqualNP.Outside.L_meta_80792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25289747190 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80792_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80792_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
