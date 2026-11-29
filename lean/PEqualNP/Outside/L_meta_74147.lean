import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74147_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74147_aux

theorem PEqualNP.Outside.L_meta_74147 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983886 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74147_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74147_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
