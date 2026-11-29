import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76313_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 24]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_76313_aux

theorem PEqualNP.Outside.L_meta_76313 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21922616500 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76313_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76313_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
