import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76053_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [20, 2]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [21, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_76053_aux

theorem PEqualNP.Outside.L_meta_76053 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19546696300 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76053_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76053_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
