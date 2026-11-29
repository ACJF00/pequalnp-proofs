import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75029_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [10, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_75029_aux

theorem PEqualNP.Outside.L_meta_75029 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808163 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75029_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75029_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
