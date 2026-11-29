import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69692_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [24, 10]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_69692_aux

theorem PEqualNP.Outside.L_meta_69692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54049697475 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69692_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69692_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
