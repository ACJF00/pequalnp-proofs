import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75364_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [13, 17]⟩, ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_75364_aux

theorem PEqualNP.Outside.L_meta_75364 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75364_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75364_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
