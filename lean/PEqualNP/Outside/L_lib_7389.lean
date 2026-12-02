import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7389_aux

def sg (c : ZMod 6 → Fin 3) (i : ZMod 6) : ℤ := if c (i - 1) = c (i + 1) then 1 else -1

def F (c : ZMod 6 → Fin 3) : ℤ :=
  sg c 0 * sg c 2 + sg c 1 * sg c 3 + sg c 2 * sg c 4 + sg c 3 * sg c 5 + sg c 4 * sg c 0 +
  sg c 5 * sg c 1 + sg c 0 * sg c 3 + sg c 1 * sg c 4 + sg c 2 * sg c 5

theorem key : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, a0 ≠ a1 → a1 ≠ a2 → a2 ≠ a3 → a3 ≠ a4 → a4 ≠ a5 →
    a5 ≠ a0 →
    1 - ((if a5 = a1 then (1:ℤ) else -1) * (if a1 = a3 then (1:ℤ) else -1) +
      (if a0 = a2 then (1:ℤ) else -1) * (if a2 = a4 then (1:ℤ) else -1) +
      (if a1 = a3 then (1:ℤ) else -1) * (if a3 = a5 then (1:ℤ) else -1) +
      (if a2 = a4 then (1:ℤ) else -1) * (if a4 = a0 then (1:ℤ) else -1) +
      (if a3 = a5 then (1:ℤ) else -1) * (if a5 = a1 then (1:ℤ) else -1) +
      (if a4 = a0 then (1:ℤ) else -1) * (if a0 = a2 then (1:ℤ) else -1) +
      (if a5 = a1 then (1:ℤ) else -1) * (if a2 = a4 then (1:ℤ) else -1) +
      (if a0 = a2 then (1:ℤ) else -1) * (if a3 = a5 then (1:ℤ) else -1) +
      (if a1 = a3 then (1:ℤ) else -1) * (if a4 = a0 then (1:ℤ) else -1)) ≤ 0 := by
  decide

theorem point (c : ZMod 6 → Fin 3) (h : ∀ i, c i ≠ c (i + 1)) : 1 - F c ≤ 0 := by
  have e0m : (0 : ZMod 6) - 1 = 5 := by decide
  have e0p : (0 : ZMod 6) + 1 = 1 := by decide
  have e1m : (1 : ZMod 6) - 1 = 0 := by decide
  have e1p : (1 : ZMod 6) + 1 = 2 := by decide
  have e2m : (2 : ZMod 6) - 1 = 1 := by decide
  have e2p : (2 : ZMod 6) + 1 = 3 := by decide
  have e3m : (3 : ZMod 6) - 1 = 2 := by decide
  have e3p : (3 : ZMod 6) + 1 = 4 := by decide
  have e4m : (4 : ZMod 6) - 1 = 3 := by decide
  have e4p : (4 : ZMod 6) + 1 = 5 := by decide
  have e5m : (5 : ZMod 6) - 1 = 4 := by decide
  have e5p : (5 : ZMod 6) + 1 = 0 := by decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  rw [e0p] at h0
  rw [e1p] at h1
  rw [e2p] at h2
  rw [e3p] at h3
  rw [e4p] at h4
  rw [e5p] at h5
  have := key (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) h0 h1 h2 h3 h4 h5
  unfold F sg
  rw [e0m, e0p, e1m, e1p, e2m, e2p, e3m, e3p, e4m, e4p, e5m, e5p]
  exact this

end PEqualNP.Outside.L_lib_7389_aux

open PEqualNP.Outside.L_lib_7389_aux in
theorem PEqualNP.Outside.L_lib_7389 : ¬ (∃ (n : ℕ) (cs : Fin n → ZMod 6 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 6, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 6,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 6, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)) := by
  rintro ⟨n, cs, hn, hp, -, h2⟩
  have H : ∀ i j : ZMod 6, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k => sg (cs k) i * sg (cs k) j) = 0 :=
    fun i j hij => h2 i j hij
  have hs : (Finset.univ : Finset (Fin n)).sum (fun k => 1 - F (cs k)) = (n : ℤ) := by
    simp only [F, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      H 0 2 (by decide), H 1 3 (by decide), H 2 4 (by decide), H 3 5 (by decide),
      H 4 0 (by decide), H 5 1 (by decide), H 0 3 (by decide), H 1 4 (by decide),
      H 2 5 (by decide)]
    simp
  have hle : (Finset.univ : Finset (Fin n)).sum (fun k => 1 - F (cs k)) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => point (cs k) (hp k))
  have : (n : ℤ) ≤ 0 := hs ▸ hle
  omega
