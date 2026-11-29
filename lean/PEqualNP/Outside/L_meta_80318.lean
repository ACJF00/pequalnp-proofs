import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80318_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [26, 20]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80318_aux

theorem PEqualNP.Outside.L_meta_80318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 20 ∧ PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67471366111 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80318_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80318_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
