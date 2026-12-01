import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120208_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120208_aux

theorem PEqualNP.Outside.L_meta_120208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421859 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120208_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120208_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
