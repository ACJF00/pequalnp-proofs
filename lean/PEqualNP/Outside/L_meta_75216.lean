import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75216_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75216_aux

theorem PEqualNP.Outside.L_meta_75216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144227 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75216_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75216_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
