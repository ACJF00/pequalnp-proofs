import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76369_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [25, 4]⟩, ⟨.or, [26, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_76369_aux

theorem PEqualNP.Outside.L_meta_76369 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67144158583 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76369_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76369_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
