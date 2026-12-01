import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120002_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120002_aux

theorem PEqualNP.Outside.L_meta_120002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163943 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120002_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120002_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
