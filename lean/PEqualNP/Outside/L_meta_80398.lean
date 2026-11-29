import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80398_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 8]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [25, 4]⟩, ⟨.or, [26, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80398_aux

theorem PEqualNP.Outside.L_meta_80398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60021145213 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80398_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80398_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
