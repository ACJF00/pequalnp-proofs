import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120232_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120232_aux

theorem PEqualNP.Outside.L_meta_120232 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428195 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120232_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120232_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
