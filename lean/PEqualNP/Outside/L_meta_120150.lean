import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120150_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [2, 13]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120150_aux

theorem PEqualNP.Outside.L_meta_120150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290657 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120150_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120150_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
