import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116164_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_116164_aux

theorem PEqualNP.Outside.L_meta_116164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17114339 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116164_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116164_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
