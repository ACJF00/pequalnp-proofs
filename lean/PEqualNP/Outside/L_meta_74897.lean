import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74897_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [18]⟩, ⟨.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74897_aux

theorem PEqualNP.Outside.L_meta_74897 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080935 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74897_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74897_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
