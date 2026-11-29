import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75978_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_75978_aux

theorem PEqualNP.Outside.L_meta_75978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39661399151 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75978_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75978_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
