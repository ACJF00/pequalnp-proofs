import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133952_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_133952_aux

theorem PEqualNP.Outside.L_meta_133952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561189 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133952_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133952_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
