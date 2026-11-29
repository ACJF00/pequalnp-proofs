import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71840_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [9, 17]⟩, ⟨.not, [19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_71840_aux

theorem PEqualNP.Outside.L_meta_71840 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497895 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71840_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71840_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
