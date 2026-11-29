import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69442_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 3]⟩, ⟨.and, [18, 7]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_69442_aux

theorem PEqualNP.Outside.L_meta_69442 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57807740343 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69442_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69442_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
