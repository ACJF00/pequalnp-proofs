import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76349_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [21, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_76349_aux

theorem PEqualNP.Outside.L_meta_76349 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23163134438 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76349_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76349_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
