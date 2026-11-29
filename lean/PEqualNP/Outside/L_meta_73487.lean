import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73487_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_73487_aux

theorem PEqualNP.Outside.L_meta_73487 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620129 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73487_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73487_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
