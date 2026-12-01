import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116302_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116302_aux

theorem PEqualNP.Outside.L_meta_116302 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17310983 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116302_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116302_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
