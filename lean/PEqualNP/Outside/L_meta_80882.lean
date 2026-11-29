import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80882_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 25]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_80882_aux

theorem PEqualNP.Outside.L_meta_80882 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32346408223 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80882_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80882_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
