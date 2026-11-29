import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75982_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [3, 21]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_75982_aux

theorem PEqualNP.Outside.L_meta_75982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37906296015 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75982_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75982_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
