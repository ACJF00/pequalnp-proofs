import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7402_aux

def R {m : ℕ} (c d : Fin m → Fin 3) : Prop := ∃ σ : Equiv.Perm (Fin 3), ∀ t, c t = σ (d t)

theorem R_of {m : ℕ} {c d : Fin m → Fin 3} (α β : Equiv.Perm (Fin 3))
    (h : ∀ t, α (c t) = β (d t)) : R c d :=
  ⟨α⁻¹ * β, fun t => by rw [Equiv.Perm.mul_apply, ← h t]; exact (Equiv.symm_apply_apply α (c t)).symm⟩

theorem R_refl {m : ℕ} (c : Fin m → Fin 3) : R c c := ⟨1, fun _ => rfl⟩

theorem R_symm {m : ℕ} {c d : Fin m → Fin 3} (h : R c d) : R d c := by
  obtain ⟨σ, h⟩ := h
  exact R_of σ 1 (fun t => by rw [Equiv.Perm.one_apply]; exact (h t).symm)

theorem R_trans {m : ℕ} {c d e : Fin m → Fin 3} (h1 : R c d) (h2 : R d e) : R c e := by
  obtain ⟨σ, h1⟩ := h1
  obtain ⟨τ, h2⟩ := h2
  exact ⟨σ * τ, fun t => by rw [h1 t, h2 t, Equiv.Perm.mul_apply]⟩

def S (m : ℕ) : Setoid (Fin m → Fin 3) :=
  ⟨R, ⟨fun c => R_refl c, fun h => R_symm h, fun h1 h2 => R_trans h1 h2⟩⟩

noncomputable def canon {m : ℕ} (c : Fin m → Fin 3) : Fin m → Fin 3 :=
  Quotient.out (Quotient.mk (S m) c)

theorem canon_R {m : ℕ} (c : Fin m → Fin 3) : R (canon c) c :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (S m) c))

theorem canon_eq {m : ℕ} {c d : Fin m → Fin 3} (h : R c d) : canon c = canon d := by
  unfold canon
  rw [Quotient.sound (s := S m) h]

def P {n : ℕ} : Bool → (Fin (n+1) → Fin 3) → Equiv.Perm (Fin 3)
  | false, c => Equiv.swap (c 0) 0
  | true, c => Equiv.swap 1 2 * Equiv.swap (c 0) 0

def g {n : ℕ} (b : Bool) (c : Fin (n+1) → Fin 3) : Fin (n+1) → Fin 3 := fun t => P b c (c t)

theorem g_zero {n : ℕ} (b : Bool) (c : Fin (n+1) → Fin 3) : g b c 0 = 0 := by
  cases b
  · show Equiv.swap (c 0) 0 (c 0) = 0
    exact Equiv.swap_apply_left _ _
  · show Equiv.swap 1 2 (Equiv.swap (c 0) 0 (c 0)) = 0
    rw [Equiv.swap_apply_left]
    decide

theorem g_R {n : ℕ} (b b' : Bool) (c c' : Fin (n+1) → Fin 3) (h : g b c = g b' c') : R c c' :=
  R_of (P b c) (P b' c') (fun t => congrFun h t)

theorem fixed : ∀ y : Fin 3, Equiv.swap (1 : Fin 3) 2 y = y → y = 0 := by decide

theorem g_ff_tt {n : ℕ} (c : Fin (n+1) → Fin 3) (h : g false c = g true c) :
    g false c = fun _ => 0 := by
  funext t
  have h1 : P false c (c t) = P true c (c t) := congrFun h t
  rw [show P true c = Equiv.swap 1 2 * P false c from rfl, Equiv.Perm.mul_apply] at h1
  exact fixed _ h1.symm

theorem part2 (n : ℕ) (T : Finset (Fin (n+1) → Fin 3))
    (hT : ∀ c₁ ∈ T, ∀ c₂ ∈ T, R c₁ c₂ → c₁ = c₂) : 2 * T.card ≤ 3 ^ n + 1 := by
  have hA : (T.image (g false)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro c hc c' hc' h
    exact hT c hc c' hc' (g_R _ _ _ _ h)
  have hB : (T.image (g true)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro c hc c' hc' h
    exact hT c hc c' hc' (g_R _ _ _ _ h)
  have hI : (T.image (g false) ∩ T.image (g true)).card ≤ 1 := by
    have hsub : T.image (g false) ∩ T.image (g true) ⊆ {fun _ => 0} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
      obtain ⟨⟨c, hc, rfl⟩, ⟨c', hc', hx⟩⟩ := hx
      have := hT c hc c' hc' (g_R _ _ _ _ hx.symm)
      subst this
      rw [Finset.mem_singleton]
      exact g_ff_tt c hx.symm
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  have hU : (T.image (g false) ∪ T.image (g true)).card ≤ 3 ^ n := by
    have hsub : T.image (g false) ∪ T.image (g true) ⊆
        (Finset.univ : Finset (Fin n → Fin 3)).image
          (fun p => (Fin.cons (0 : Fin 3) p : Fin (n+1) → Fin 3)) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
      have h0 : x 0 = 0 := by
        rcases hx with ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ <;> exact g_zero _ _
      rw [Finset.mem_image]
      refine ⟨Fin.tail x, Finset.mem_univ _, ?_⟩
      show (Fin.cons (0 : Fin 3) (Fin.tail x) : Fin (n+1) → Fin 3) = x
      rw [← h0]
      exact Fin.cons_self_tail x
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp
  have := Finset.card_union_add_card_inter (T.image (g false)) (T.image (g true))
  omega

theorem part3 (n : ℕ) (F : Finset (Finset (Fin (n+1) → Fin 3)))
    (hF : ∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin (n+1) → Fin 3), c ∈ S →
      (fun t => σ (c t)) ∈ S) :
    F.card ≤ 2 ^ ((3 ^ n + 1) / 2) := by
  set Reps := (Finset.univ : Finset (Fin (n+1) → Fin 3)).image canon with hReps
  have hR : 2 * Reps.card ≤ 3 ^ n + 1 := by
    apply part2 n Reps
    intro c₁ h₁ c₂ h₂ h
    rw [hReps, Finset.mem_image] at h₁ h₂
    obtain ⟨a, _, rfl⟩ := h₁
    obtain ⟨b, _, rfl⟩ := h₂
    apply canon_eq
    exact R_trans (R_symm (canon_R a)) (R_trans h (canon_R b))
  have memR : ∀ S ∈ F, ∀ c d : Fin (n+1) → Fin 3, R d c → c ∈ S → d ∈ S := by
    intro S hS c d hdc hc
    obtain ⟨σ, h⟩ := hdc
    have : d = fun t => σ (c t) := funext h
    rw [this]
    exact hF S hS σ c hc
  have hmem : ∀ S ∈ F, ∀ c, c ∈ S ↔ canon c ∈ S := by
    intro S hS c
    exact ⟨fun hc => memR S hS _ _ (canon_R c) hc,
      fun hc => memR S hS _ _ (R_symm (canon_R c)) hc⟩
  have hcard : F.card ≤ Reps.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun S => S ∩ Reps)
    · intro S _
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.inter_subset_right
    · intro S hS S' hS' h
      have h' : S ∩ Reps = S' ∩ Reps := h
      ext c
      rw [hmem S hS, hmem S' hS']
      have hr : canon c ∈ Reps := Finset.mem_image_of_mem canon (Finset.mem_univ c)
      have e := Finset.ext_iff.mp h' (canon c)
      rw [Finset.mem_inter, Finset.mem_inter] at e
      exact ⟨fun hx => (e.mp ⟨hx, hr⟩).1, fun hx => (e.mpr ⟨hx, hr⟩).1⟩
  rw [Finset.card_powerset] at hcard
  refine hcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  generalize 3 ^ n = m at hR
  omega

end PEqualNP.Outside.L_lib_7402_aux

theorem PEqualNP.Outside.L_lib_7402 : ∀ (k : ℕ), 1 ≤ k →
  (Fintype.card (Fin k → Fin 3) = 3 ^ k) ∧
  (∀ T : Finset (Fin k → Fin 3),
    (∀ c₁ ∈ T, ∀ c₂ ∈ T, (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c₁ t = σ (c₂ t)) → c₁ = c₂) →
    2 * Finset.card T ≤ 3 ^ (k - 1) + 1) ∧
  (∀ F : Finset (Finset (Fin k → Fin 3)),
    (∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin k → Fin 3), c ∈ S → (fun t => σ (c t)) ∈ S) →
    Finset.card F ≤ 2 ^ ((3 ^ (k - 1) + 1) / 2)) := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ⟨by simp, fun T hT => PEqualNP.Outside.L_lib_7402_aux.part2 n T hT,
    fun F hF => PEqualNP.Outside.L_lib_7402_aux.part3 n F hF⟩
