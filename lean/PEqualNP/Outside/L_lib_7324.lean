import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7324_aux

def mu (d : Fin 4 → Bool) : ℚ :=
    if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 0 then (0 : ℚ)
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 1 then (3 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 2 then (2 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 3 then (1 : ℚ) / 32
    else (4 : ℚ) / 32

def sgn (b : Bool) : ℚ := if b then -1 else 1

def act : Option (Fin 4) → Fin 4 → Bool
  | none, _ => false
  | some o, j => decide (o ≠ j)

def w : Option (Fin 4) → ℚ
  | none => 1 / 16
  | some _ => -1 / 64

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

lemma mu_eq (d : Fin 4 → Bool) :
    mu d = ∑ t : Option (Fin 4), w t * ∏ j : Fin 4, (if act t j = true then sgn (d j) else 1) := by
  unfold mu
  simp only [Fintype.sum_option, Fin.sum_univ_four, Fin.prod_univ_four, Finset.card_filter, w, act]
  generalize d 0 = a
  generalize d 1 = b
  generalize d 2 = c
  generalize d 3 = e
  cases a <;> cases b <;> cases c <;> cases e <;> norm_num [sgn]

def flip {n : ℕ} (v : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun y => if y = v then !x y else x y

lemma flip_inv {n : ℕ} (v : Fin n) : Function.Involutive (flip v) := by
  intro x
  funext y
  unfold flip
  by_cases h : y = v <;> simp [h]

lemma sgn_flip {n : ℕ} (v : Fin n) (x : Fin n → Bool) (y : Fin n) :
    sgn (flip v x y) = (if y = v then (-1 : ℚ) else 1) * sgn (x y) := by
  unfold flip
  by_cases h : y = v
  · simp only [h, ite_true]
    cases x v <;> norm_num [sgn]
  · simp [h]

def term {n m : ℕ} (S : Fin m → Fin 4 → Fin n) (f : Fin m → Fin 4 → Bool)
    (τ : Fin m → Option (Fin 4)) (x : Fin n → Bool) : ℚ :=
  ∏ c, (w (τ c) * ∏ j, (if act (τ c) j = true then sgn (x (S c j)) * sgn (f c j) else 1))

lemma vanish {n m : ℕ} (S : Fin m → Fin 4 → Fin n) (f : Fin m → Fin 4 → Bool)
    (hyp : ∀ (B : Finset (Fin m)), B.Nonempty →
      ∀ (om : Fin m → Fin 4),
        ∃ (v : Fin n),
          (Finset.univ.filter (fun p : Fin m × Fin 4 =>
            p.1 ∈ B ∧ p.2 ≠ om p.1 ∧ S p.1 p.2 = v)).card % 2 = 1)
    (τ : Fin m → Option (Fin 4)) (hτ : τ ≠ fun _ => none) :
    ∑ x : Fin n → Bool, term S f τ x = 0 := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = Finset.univ.filter (fun c => τ c ≠ none) :=
    ⟨_, rfl⟩
  have hBne : B.Nonempty := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hτ
    exact ⟨c, by simp [hB, hc]⟩
  obtain ⟨v, hv⟩ := hyp B hBne (fun c => (τ c).getD 0)
  have hiff : ∀ p : Fin m × Fin 4,
      (p.1 ∈ B ∧ p.2 ≠ (τ p.1).getD 0) ↔ act (τ p.1) p.2 = true := by
    intro p
    rcases h : τ p.1 with _ | o
    · rw [hB, Finset.mem_filter, h]
      constructor
      · rintro ⟨⟨_, hc⟩, _⟩
        exact absurd rfl hc
      · intro hh
        simp only [act, Bool.false_eq_true] at hh
    · rw [hB, Finset.mem_filter, h, Option.getD_some]
      simp only [act, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hne⟩ e
        exact hne e.symm
      · intro hne
        exact ⟨⟨Finset.mem_univ _, Option.some_ne_none o⟩, fun e => hne e.symm⟩
  have hcard : (Finset.univ.filter (fun p : Fin m × Fin 4 =>
      act (τ p.1) p.2 = true ∧ S p.1 p.2 = v)).card % 2 = 1 := by
    have : (Finset.univ.filter (fun p : Fin m × Fin 4 =>
        p.1 ∈ B ∧ p.2 ≠ (τ p.1).getD 0 ∧ S p.1 p.2 = v)) =
        Finset.univ.filter (fun p : Fin m × Fin 4 => act (τ p.1) p.2 = true ∧ S p.1 p.2 = v) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hiff p, and_assoc]
    rw [← this]
    exact hv
  have h3 : ∏ c : Fin m, ∏ j : Fin 4,
      (if act (τ c) j = true ∧ S c j = v then (-1 : ℚ) else 1) = -1 := by
    rw [← Fintype.prod_prod_type' (fun c j => if act (τ c) j = true ∧ S c j = v then (-1 : ℚ) else 1)]
    rw [← Finset.prod_filter, Finset.prod_const]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr hcard)
  have hflip : ∀ x, term S f τ (flip v x) = - term S f τ x := by
    intro x
    have h1 : ∀ c j, (if act (τ c) j = true then sgn (flip v x (S c j)) * sgn (f c j) else 1) =
        (if act (τ c) j = true ∧ S c j = v then (-1 : ℚ) else 1) *
          (if act (τ c) j = true then sgn (x (S c j)) * sgn (f c j) else 1) := by
      intro c j
      rw [sgn_flip]
      by_cases ha : act (τ c) j = true <;> by_cases hs : S c j = v <;> simp [ha, hs]
    have h2 : term S f τ (flip v x) =
        (∏ c : Fin m, ∏ j : Fin 4,
          (if act (τ c) j = true ∧ S c j = v then (-1 : ℚ) else 1)) * term S f τ x := by
      unfold term
      simp only [h1, Finset.prod_mul_distrib]
      ring
    rw [h2, h3]
    ring
  have := Equiv.sum_comp (Function.Involutive.toPerm (flip v) (flip_inv v)) (term S f τ)
  simp only [Function.Involutive.coe_toPerm, hflip, Finset.sum_neg_distrib] at this
  linarith

end PEqualNP.Outside.L_lib_7324_aux

open PEqualNP.Outside.L_lib_7324_aux in
theorem PEqualNP.Outside.L_lib_7324 : ∀ (n m : ℕ) (S : Fin m → Fin 4 → Fin n),
  let mu : (Fin 4 → Bool) → ℚ := fun d =>
    if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 0 then (0 : ℚ)
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 1 then (3 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 2 then (2 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 3 then (1 : ℚ) / 32
    else (4 : ℚ) / 32
  (∀ (B : Finset (Fin m)), B.Nonempty →
    ∀ (om : Fin m → Fin 4),
      ∃ (v : Fin n),
        (Finset.univ.filter (fun p : Fin m × Fin 4 =>
          p.1 ∈ B ∧ p.2 ≠ om p.1 ∧ S p.1 p.2 = v)).card % 2 = 1) →
  ∀ (f : Fin m → Fin 4 → Bool),
    Finset.univ.sum (fun x : Fin n → Bool =>
      Finset.univ.prod (fun c : Fin m => mu (fun j : Fin 4 => xor (x (S c j)) (f c j)))) =
    (2 : ℚ) ^ n / (16 : ℚ) ^ m := by
  intro n m S mu0 hyp f
  show Finset.univ.sum (fun x : Fin n → Bool =>
      Finset.univ.prod (fun c : Fin m =>
        PEqualNP.Outside.L_lib_7324_aux.mu (fun j : Fin 4 => xor (x (S c j)) (f c j)))) = _
  have key : ∀ x : Fin n → Bool,
      ∏ c : Fin m, PEqualNP.Outside.L_lib_7324_aux.mu (fun j : Fin 4 => xor (x (S c j)) (f c j)) =
        ∑ τ : Fin m → Option (Fin 4), term S f τ x := by
    intro x
    simp only [mu_eq, sgn_xor, term]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [key]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp [term, act, w, Finset.card_univ]
    ring
  · intro τ _ hτ
    exact vanish S f hyp τ hτ
  · intro h
    exact absurd (Finset.mem_univ _) h
