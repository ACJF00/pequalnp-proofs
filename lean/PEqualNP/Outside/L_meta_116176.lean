import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116176_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_116176_aux

theorem PEqualNP.Outside.L_meta_116176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144897 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116176_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116176_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
