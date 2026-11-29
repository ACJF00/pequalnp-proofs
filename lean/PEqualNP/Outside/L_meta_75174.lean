import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75174_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [4, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_75174_aux

theorem PEqualNP.Outside.L_meta_75174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080879 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75174_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75174_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
