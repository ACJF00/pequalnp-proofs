import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80306_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80306_aux

theorem PEqualNP.Outside.L_meta_80306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59024938094 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80306_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80306_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
