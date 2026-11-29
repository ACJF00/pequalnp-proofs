import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75331_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_75331_aux

theorem PEqualNP.Outside.L_meta_75331 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33529059 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75331_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75331_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
