import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80944_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [25, 9]⟩, ⟨.or, [26, 10]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [30, 19]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80944_aux

theorem PEqualNP.Outside.L_meta_80944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65964260619 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80944_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80944_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
