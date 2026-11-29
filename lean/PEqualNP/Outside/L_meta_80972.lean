import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80972_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [26, 10]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [30, 19]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80972_aux

theorem PEqualNP.Outside.L_meta_80972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63658841434 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80972_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80972_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
