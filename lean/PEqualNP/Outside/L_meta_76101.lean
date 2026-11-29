import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76101_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [18, 3]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [21, 2]⟩, ⟨.or, [22, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [23, 24]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76101_aux

theorem PEqualNP.Outside.L_meta_76101 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29009636988 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76101_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76101_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
