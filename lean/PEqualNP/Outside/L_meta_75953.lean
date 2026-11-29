import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75953_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_75953_aux

theorem PEqualNP.Outside.L_meta_75953 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75953_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75953_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
