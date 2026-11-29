import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76414_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76414_aux

theorem PEqualNP.Outside.L_meta_76414 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64627457913 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76414_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76414_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
