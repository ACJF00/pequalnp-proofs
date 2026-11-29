import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80298_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80298_aux

theorem PEqualNP.Outside.L_meta_80298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50015328919 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80298_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80298_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
