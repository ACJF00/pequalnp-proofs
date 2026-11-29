import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80724_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [21, 3]⟩, ⟨.or, [26, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80724_aux

theorem PEqualNP.Outside.L_meta_80724 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34872483413 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80724_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80724_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
