import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116086_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_116086_aux

theorem PEqualNP.Outside.L_meta_116086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17047783 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116086_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116086_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
