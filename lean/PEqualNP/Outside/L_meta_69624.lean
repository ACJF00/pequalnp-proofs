import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69624_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [22, 9]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [27, 10]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [30, 21]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_69624_aux

theorem PEqualNP.Outside.L_meta_69624 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31461167577 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69624_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69624_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
