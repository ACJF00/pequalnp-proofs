import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4688_aux

theorem sum3 {α M : Type} [AddCommMonoid M] [DecidableEq α] {R : Finset α} {a b d : α}
    (ha : a ∈ R) (hb : b ∈ R) (hd : d ∈ R) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (f : α → M) (hf : ∀ p, p ≠ a → p ≠ b → p ≠ d → f p = 0) :
    ∑ p ∈ R, f p = f a + (f b + f d) := by
  have hsub : ({a, b, d} : Finset α) ⊆ R := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub (fun p _ hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact hf p hp.1 hp.2.1 hp.2.2)]
  rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
    Finset.sum_singleton]

theorem mem_filter_any {α : Type} [Fintype α] (q : α → Prop) (inst : DecidablePred q) (x : α)
    (hx : q x) : x ∈ @Finset.filter α q inst Finset.univ :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

end PEqualNP.Outside.L_lib_4688_aux

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4688 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  dsimp only at h
  have h2 := Finset.ext_iff.mp h ![true, false, true, false, false, false]
  have ha : (![true, false, false, false, false, false] : Fin 6 → Bool) ∈
      (Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat)
        ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hb : (![false, false, true, false, false, false] : Fin 6 → Bool) ∈
      (Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat)
        ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hd : (![false, false, false, false, false, false] : Fin 6 → Bool) ∈
      (Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat)
        ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hP : (![true, false, true, false, false, false] : Fin 6 → Bool) ∉
      (Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat)
        ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))) :=
    fun hx => absurd (Finset.mem_filter.mp hx).2 (by decide)
  apply hP
  refine h2.mpr (PEqualNP.Outside.L_lib_4688_aux.mem_filter_any _ _ _ ⟨fun p =>
    if p = ![true, false, false, false, false, false] then 1
    else if p = ![false, false, true, false, false, false] then 1
    else if p = ![false, false, false, false, false, false] then 2 else 0, ?_, ?_⟩)
  · rw [PEqualNP.Outside.L_lib_4688_aux.sum3 ha hb hd (by decide) (by decide) (by decide)]
    · decide
    · intro p h1 h2 h3
      simp only [h1, h2, h3, if_false]
  · intro i
    rw [PEqualNP.Outside.L_lib_4688_aux.sum3 ha hb hd (by decide) (by decide) (by decide)]
    · revert i
      decide
    · intro p h1 h2 h3
      simp only [h1, h2, h3, if_false, zero_mul]
