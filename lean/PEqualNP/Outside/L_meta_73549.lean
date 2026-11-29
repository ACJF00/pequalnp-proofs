import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73549_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 18]⟩, ⟨.or, [1, 18]⟩, ⟨.or, [17, 20]⟩, ⟨.not, [19]⟩, ⟨.and, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_73549_aux

theorem PEqualNP.Outside.L_meta_73549 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755619 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73549_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73549_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
