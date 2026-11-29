import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74755_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩, ⟨.not, [19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [5, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74755_aux

theorem PEqualNP.Outside.L_meta_74755 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983777 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74755_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74755_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
