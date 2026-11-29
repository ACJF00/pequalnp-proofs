import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80496_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [27, 28]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_80496_aux

theorem PEqualNP.Outside.L_meta_80496 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23483053890 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80496_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80496_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
