import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76441_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_76441_aux

theorem PEqualNP.Outside.L_meta_76441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46278965471 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76441_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76441_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
