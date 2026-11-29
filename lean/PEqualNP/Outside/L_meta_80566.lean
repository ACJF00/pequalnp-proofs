import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80566_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [4, 22]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80566_aux

theorem PEqualNP.Outside.L_meta_80566 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10160997573 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80566_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80566_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
