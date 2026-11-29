import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80954_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [21, 10]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [2, 23]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [25, 10]⟩, ⟨.and, [4, 26]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 27]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80954_aux

theorem PEqualNP.Outside.L_meta_80954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3686755285 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80954_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80954_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
