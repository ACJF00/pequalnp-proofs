import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120102_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.not, [1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120102_aux

theorem PEqualNP.Outside.L_meta_120102 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397646 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120102_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120102_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
