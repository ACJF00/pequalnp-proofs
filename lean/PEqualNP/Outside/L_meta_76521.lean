import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76521_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [23, 9]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_76521_aux

theorem PEqualNP.Outside.L_meta_76521 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41574713725 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76521_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76521_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
