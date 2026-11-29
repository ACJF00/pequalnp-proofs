import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80596_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [19, 3]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80596_aux

theorem PEqualNP.Outside.L_meta_80596 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24261988089 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80596_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80596_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
