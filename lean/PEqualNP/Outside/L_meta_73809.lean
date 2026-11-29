import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73809_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [18, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_73809_aux

theorem PEqualNP.Outside.L_meta_73809 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922607 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73809_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73809_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
