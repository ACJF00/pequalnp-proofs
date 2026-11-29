import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74997_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74997_aux

theorem PEqualNP.Outside.L_meta_74997 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32740449 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74997_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74997_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
