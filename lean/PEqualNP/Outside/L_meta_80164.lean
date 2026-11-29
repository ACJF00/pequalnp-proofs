import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80164_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 9]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80164_aux

theorem PEqualNP.Outside.L_meta_80164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51486290672 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80164_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80164_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
