import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75976_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 8]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [25, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_75976_aux

theorem PEqualNP.Outside.L_meta_75976 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63743412852 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75976_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75976_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
