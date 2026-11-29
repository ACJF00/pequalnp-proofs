import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80282_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [21, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80282_aux

theorem PEqualNP.Outside.L_meta_80282 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80282_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80282_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
