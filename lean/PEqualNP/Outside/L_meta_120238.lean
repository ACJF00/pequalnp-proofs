import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120238_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_120238_aux

theorem PEqualNP.Outside.L_meta_120238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430307 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120238_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120238_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
