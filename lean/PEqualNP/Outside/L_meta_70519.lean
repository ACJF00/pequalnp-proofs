import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70519_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70519_aux

theorem PEqualNP.Outside.L_meta_70519 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16223265 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70519_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70519_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
