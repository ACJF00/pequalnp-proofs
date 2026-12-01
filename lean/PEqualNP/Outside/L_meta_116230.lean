import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116230_aux

def circ : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116230_aux

theorem PEqualNP.Outside.L_meta_116230 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17269793 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116230_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116230_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
