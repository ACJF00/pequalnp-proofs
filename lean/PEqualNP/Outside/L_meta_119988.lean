import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_119988_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_119988_aux

theorem PEqualNP.Outside.L_meta_119988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130183 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_119988_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_119988_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
