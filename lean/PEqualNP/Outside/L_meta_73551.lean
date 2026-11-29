import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73551_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [22, 21]⟩], 23⟩

end PEqualNP.Outside.L_meta_73551_aux

theorem PEqualNP.Outside.L_meta_73551 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755622 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73551_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73551_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
