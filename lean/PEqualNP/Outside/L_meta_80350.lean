import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80350_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [24, 9]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [3, 26]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 27]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80350_aux

theorem PEqualNP.Outside.L_meta_80350 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6169492835 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80350_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80350_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
