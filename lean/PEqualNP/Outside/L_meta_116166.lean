import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116166_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [16, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_116166_aux

theorem PEqualNP.Outside.L_meta_116166 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17114341 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116166_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116166_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
