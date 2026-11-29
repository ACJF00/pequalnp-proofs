import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80968_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 25]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_80968_aux

theorem PEqualNP.Outside.L_meta_80968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31696985437 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80968_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80968_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
