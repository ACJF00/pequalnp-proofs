import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76105_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [25, 23]⟩, ⟨.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_76105_aux

theorem PEqualNP.Outside.L_meta_76105 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6302292373 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76105_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76105_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
