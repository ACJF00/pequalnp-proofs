import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_119972_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_119972_aux

theorem PEqualNP.Outside.L_meta_119972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129127 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_119972_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_119972_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
