import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116078_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_116078_aux

theorem PEqualNP.Outside.L_meta_116078 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046759 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116078_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116078_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
