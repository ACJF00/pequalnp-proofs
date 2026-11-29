import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80416_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 11]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [10, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_80416_aux

theorem PEqualNP.Outside.L_meta_80416 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18073775248 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80416_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80416_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
