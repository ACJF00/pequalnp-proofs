import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74870_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74870_aux

theorem PEqualNP.Outside.L_meta_74870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080609 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74870_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74870_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
