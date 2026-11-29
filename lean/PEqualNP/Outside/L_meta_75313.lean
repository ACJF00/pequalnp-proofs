import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75313_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [18, 21]⟩, ⟨.not, [22]⟩], 23⟩

end PEqualNP.Outside.L_meta_75313_aux

theorem PEqualNP.Outside.L_meta_75313 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33349103 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75313_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75313_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
