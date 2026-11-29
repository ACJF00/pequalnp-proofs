import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80466_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [23, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80466_aux

theorem PEqualNP.Outside.L_meta_80466 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13092769718 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80466_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80466_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
