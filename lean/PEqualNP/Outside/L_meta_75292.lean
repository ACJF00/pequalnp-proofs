import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75292_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_75292_aux

theorem PEqualNP.Outside.L_meta_75292 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275367 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75292_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75292_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
