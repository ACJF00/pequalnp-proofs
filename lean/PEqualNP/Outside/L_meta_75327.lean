import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75327_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 12]⟩], 14⟩

end PEqualNP.Outside.L_meta_75327_aux

theorem PEqualNP.Outside.L_meta_75327 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33524835 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75327_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75327_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
