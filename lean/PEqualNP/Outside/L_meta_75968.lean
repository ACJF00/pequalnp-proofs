import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75968_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_75968_aux

theorem PEqualNP.Outside.L_meta_75968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37601691097 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75968_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75968_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
