import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116364_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [13]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116364_aux

theorem PEqualNP.Outside.L_meta_116364 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318375 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116364_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116364_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
