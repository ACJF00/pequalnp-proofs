import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76160_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 8]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [26, 3]⟩, ⟨.or, [27, 4]⟩, ⟨.and, [28, 11]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [30, 21]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_76160_aux

theorem PEqualNP.Outside.L_meta_76160 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7429580793 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76160_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76160_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
