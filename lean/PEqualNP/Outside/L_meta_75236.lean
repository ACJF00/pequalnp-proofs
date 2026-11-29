import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75236_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [0]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75236_aux

theorem PEqualNP.Outside.L_meta_75236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33146415 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75236_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75236_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
