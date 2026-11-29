import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80868_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [17, 3]⟩, ⟨.and, [22, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80868_aux

theorem PEqualNP.Outside.L_meta_80868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48473654614 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80868_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80868_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
