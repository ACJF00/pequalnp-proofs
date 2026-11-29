import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73835_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_73835_aux

theorem PEqualNP.Outside.L_meta_73835 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953195 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73835_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73835_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
