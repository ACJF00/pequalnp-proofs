import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75374_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [15]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_75374_aux

theorem PEqualNP.Outside.L_meta_75374 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33554159 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75374_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75374_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
