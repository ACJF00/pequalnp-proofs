import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70522_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70522_aux

theorem PEqualNP.Outside.L_meta_70522 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16223329 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70522_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70522_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
