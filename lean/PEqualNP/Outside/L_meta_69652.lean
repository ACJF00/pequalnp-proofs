import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69652_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [24, 8]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_69652_aux

theorem PEqualNP.Outside.L_meta_69652 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13462634227 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69652_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69652_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
