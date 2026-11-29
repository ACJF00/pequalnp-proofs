import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76443_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 8]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [23, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_76443_aux

theorem PEqualNP.Outside.L_meta_76443 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76443_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76443_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
