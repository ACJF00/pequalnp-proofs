import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70550_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [17]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70550_aux

theorem PEqualNP.Outside.L_meta_70550 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229569 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70550_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70550_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
