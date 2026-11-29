import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81002_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_81002_aux

theorem PEqualNP.Outside.L_meta_81002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39869375798 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81002_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81002_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
