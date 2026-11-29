import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75352_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [5, 17]⟩, ⟨.and, [6, 19]⟩, ⟨.or, [17, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_75352_aux

theorem PEqualNP.Outside.L_meta_75352 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541479 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75352_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75352_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
