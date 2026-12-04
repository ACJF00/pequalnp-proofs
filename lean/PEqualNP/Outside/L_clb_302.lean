import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_302_aux

def mm (n E z : Nat) : Nat := if z < 5*n then 0 else min (2*n) (E - 2*n*(z-5*n))

theorem mm_le (n E z : Nat) : mm n E z ≤ 2*n ∧ (z < 5*n → mm n E z = 0) := by
  unfold mm
  split_ifs with h
  · simp
  · exact ⟨min_le_left _ _, fun h' => absurd h' h⟩

def row (n E z : Nat) : List Bool :=
  if z < 3*n then List.replicate z false
  else List.replicate n false ++ List.replicate (2*n) true ++
    List.replicate (mm n E z) true ++ List.replicate (z - 3*n - mm n E z) false

theorem row_len (n E z : Nat) : (row n E z).length = z := by
  obtain ⟨h1, h2⟩ := mm_le n E z
  unfold row
  split_ifs with h
  · simp
  · simp only [List.length_append, List.length_replicate]
    by_cases h5 : z < 5*n
    · have := h2 h5; omega
    · omega

theorem row_getD (n E z u : Nat) (hu : u < z) :
    (row n E z).getD u false = decide (3*n ≤ z ∧ n ≤ u ∧ u < 3*n + mm n E z) := by
  unfold row
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hu]
    simp
    omega
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate,
      List.length_append, List.length_replicate]
    split_ifs <;> (try simp) <;> omega

theorem row_cnt (n E z : Nat) :
    (row n E z).count true = if z < 3*n then 0 else 2*n + mm n E z := by
  unfold row
  split_ifs <;> simp [List.count_append, List.count_replicate]

def fixed (n E : Nat) : List Bool := (List.range' n (7*n)).flatMap (row n E)

theorem tri_succ (z : Nat) : (z+1)*z/2 = z*(z-1)/2 + z := by
  cases z with
  | zero => rfl
  | succ k =>
    have h : (k+1+1)*(k+1) = (k+1)*k + 2*(k+1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

theorem tri_mono {a b : Nat} (h : a ≤ b) : a*(a-1)/2 ≤ b*(b-1)/2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_mono' {a b : Nat} (h : a + 1 ≤ b) : a*(a-1)/2 + a ≤ b*(b-1)/2 := by
  have h1 := tri_mono h
  have h2 := tri_succ a
  simp only [Nat.add_sub_cancel] at h1
  omega

theorem fl_len (n E : Nat) : ∀ k s : Nat,
    ((List.range' s k).flatMap (row n E)).length + s*(s-1)/2 = (s+k)*(s+k-1)/2
  | 0, s => by simp
  | k+1, s => by
    rw [List.range'_succ, List.flatMap_cons, List.length_append, row_len]
    have ih := fl_len n E k (s+1)
    have h1 := tri_succ s
    simp only [Nat.add_sub_cancel] at ih
    have e : s + 1 + k = s + (k+1) := by omega
    rw [e] at ih
    omega

theorem fl_getD (n E z u : Nat) (hu : u < z) : ∀ k s : Nat, s ≤ z → z < s + k →
    ((List.range' s k).flatMap (row n E)).getD (z*(z-1)/2 + u - s*(s-1)/2) false
      = (row n E z).getD u false
  | 0, s, h1, h2 => by omega
  | k+1, s, h1, h2 => by
    rw [List.range'_succ, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append,
      row_len]
    split_ifs with hlt
    · rw [← List.getD_eq_getElem?_getD]
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
      · congr 1
        omega
      · exfalso
        have := tri_mono' hlt'
        omega
    · rw [← List.getD_eq_getElem?_getD]
      have hz : s + 1 ≤ z := by
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
        · omega
        · omega
      have ih := fl_getD n E z u hu k (s+1) hz (by omega)
      rw [← ih]
      have h3 := tri_succ s
      have h4 := tri_mono hz
      simp only [Nat.add_sub_cancel] at h4 ih ⊢
      congr 1
      omega

theorem big_getD (n E : Nat) (bits : List Bool) (hb : bits.length = n*(n-1)/2) (z u : Nat)
    (hz1 : n ≤ z) (hz2 : z < 8*n) (hu : u < z) :
    (bits ++ fixed n E).getD (z*(z-1)/2+u) false
      = decide (3*n ≤ z ∧ n ≤ u ∧ u < 3*n + mm n E z) := by
  have hm := tri_mono hz1
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, if_neg (by omega),
    ← List.getD_eq_getElem?_getD, hb, fixed, fl_getD n E z u hu (7*n) n hz1 (by omega),
    row_getD n E z u hu]

theorem small_getD (n : Nat) (bits l : List Bool) (hb : bits.length = n*(n-1)/2) (z u : Nat)
    (hz : z < n) (hu : u < z) :
    (bits ++ l).getD (z*(z-1)/2+u) false = bits.getD (z*(z-1)/2+u) false := by
  have := tri_mono' (a := z) (b := n) hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, if_pos (by omega),
    ← List.getD_eq_getElem?_getD]

theorem cnt_const (f : Nat → List Bool) (c s : Nat) : ∀ k : Nat,
    (∀ j, j < k → (f (s+j)).count true = c) → ((List.range' s k).flatMap f).count true = c*k
  | 0, _ => by simp
  | k+1, h => by
    rw [List.range'_concat, List.flatMap_append, List.count_append,
      cnt_const f c s k (fun j hj => h j (by omega))]
    have := h k (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.one_mul, this]
    rw [Nat.mul_succ]

theorem cnt_min (f : Nat → List Bool) (c E s : Nat)
    (h : ∀ j, (f (s+j)).count true = c + min c (E - c*j)) : ∀ k : Nat,
    ((List.range' s k).flatMap f).count true = c*k + min E (c*k)
  | 0 => by simp
  | k+1 => by
    rw [List.range'_concat, List.flatMap_append, List.count_append, cnt_min f c E s h k]
    have := h k
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.one_mul, this]
    rw [Nat.mul_succ]
    generalize c*k = A
    omega

theorem fixed_cnt (n E : Nat) :
    (fixed n E).count true = 0*(2*n) + 2*n*(2*n) + (2*n*(3*n) + min E (2*n*(3*n))) := by
  have e1 : List.range' n (2*n) ++ List.range' (3*n) (2*n) = List.range' n (4*n) := by
    have := @List.range'_append n (2*n) (2*n) 1
    rw [show n + 1*(2*n) = 3*n by omega, show 2*n+2*n = 4*n by omega] at this
    exact this
  have e2 : List.range' n (4*n) ++ List.range' (5*n) (3*n) = List.range' n (7*n) := by
    have := @List.range'_append n (4*n) (3*n) 1
    rw [show n + 1*(4*n) = 5*n by omega, show 4*n+3*n = 7*n by omega] at this
    exact this
  unfold fixed
  rw [← e2, ← e1, List.flatMap_append, List.flatMap_append, List.count_append,
    List.count_append]
  rw [cnt_const (row n E) 0 n (2*n) (fun j hj => by rw [row_cnt, if_pos (by omega)]),
    cnt_const (row n E) (2*n) (3*n) (2*n) (fun j hj => by
      rw [row_cnt, if_neg (by omega)]
      have := (mm_le n E (3*n+j)).2 (by omega)
      omega),
    cnt_min (row n E) (2*n) E (5*n) (fun j => by
      rw [row_cnt, if_neg (by omega)]
      unfold mm
      rw [if_neg (by omega)]
      simp)]

end PEqualNP.Outside.L_clb_302_aux

open PEqualNP.Outside.L_clb_302_aux in
theorem PEqualNP.Outside.L_clb_302 : ∀ n w : Nat, 1 ≤ n →
  let clique := fun (v r : Nat) (bits : List Bool) =>
    ∃ vs : List Nat, vs.Nodup ∧ vs.length = r ∧ (∀ u ∈ vs, u < v) ∧
      ∀ u ∈ vs, ∀ z ∈ vs, u < z →
        bits.getD (z * (z - 1) / 2 + u) false = true
  ∃ fixed : List Bool,
    (∀ yes no : List Bool, yes.length = no.length → ∀ i : Nat,
      ((yes ++ fixed).getD i false = true ∧ (no ++ fixed).getD i false = false) ↔
        (yes.getD i false = true ∧ no.getD i false = false)) ∧
    (∀ r : Nat, 4 ≤ r → ∀ bits : List Bool,
      bits.length = n * (n - 1) / 2 → bits.count true = w →
      (bits ++ fixed).length = 8 * n * (8 * n - 1) / 2 ∧
      (bits ++ fixed).count true = (8 * n * (8 * n - 1) / 2) / 2 ∧
      (clique (8 * n) r (bits ++ fixed) ↔ clique n r bits) ∧
      (∀ v : Nat, 3 * n ≤ v → v < 8 * n →
        (bits ++ fixed).getD (v * (v - 1) / 2 + n) false = true)) := by
  intro n w hn clique
  refine ⟨fixed n ((8*n*(8*n-1)/2)/2 - w - 10*(n*n)), ?_, ?_⟩
  · intro yes no hlen i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, ← hlen]
    split_ifs with hi
    · exact Iff.rfl
    · constructor
      · rintro ⟨h1, h2⟩
        rw [h1] at h2
        exact absurd h2 (by decide)
      · rintro ⟨h1, _⟩
        rw [List.getElem?_eq_none (by omega)] at h1
        simp at h1
  · intro r hr bits hb hw
    generalize hE : (8*n*(8*n-1)/2)/2 - w - 10*(n*n) = E
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := fl_len n E (7*n) n
      rw [show n + 7*n = 8*n by omega] at this
      rw [List.length_append, fixed]
      omega
    · rw [List.count_append, fixed_cnt, hw]
      have h1 : 2*n*(2*n) = 4*(n*n) := by ring
      have h2 : 2*n*(3*n) = 6*(n*n) := by ring
      have h3 : 8*n*(8*n-1) + 8*n = 64*(n*n) := by
        rw [show 8*n*(8*n-1) + 8*n = 8*n*(8*n-1+1) by ring, Nat.sub_add_cancel (by omega)]
        ring
      have h4 : n*(n-1) ≤ n*n := Nat.mul_le_mul_left _ (by omega)
      have h5 : n ≤ n*n := Nat.le_mul_self n
      have h6 : w ≤ n*(n-1)/2 := by
        rw [← hw, ← hb]
        exact List.count_le_length
      rw [h1, h2]
      omega
    · simp only [clique]
      constructor
      · rintro ⟨vs, hnd, hlen, hlt, hadj⟩
        by_cases hall : ∀ u ∈ vs, u < n
        · refine ⟨vs, hnd, hlen, hall, fun u hu z hz huz => ?_⟩
          have := hadj u hu z hz huz
          rwa [small_getD n bits _ hb z u (hall z hz) huz] at this
        · exfalso
          push_neg at hall
          obtain ⟨x, hx, hxn⟩ := hall
          have hge : ∀ y ∈ vs, n ≤ y := by
            intro y hy
            rcases lt_trichotomy y x with h | h | h
            · have := hadj y hy x hx h
              rw [big_getD n E bits hb x y hxn (hlt x hx) h] at this
              simp at this
              omega
            · omega
            · omega
          let lv : Nat → Fin 3 := fun v => if v < 3*n then 0 else if v < 5*n then 1 else 2
          have key : ∀ u ∈ vs, ∀ z ∈ vs, u < z → lv u ≠ lv z := by
            intro u hu z hz huz
            have := hadj u hu z hz huz
            rw [big_getD n E bits hb z u (hge z hz) (hlt z hz) huz] at this
            simp at this
            have hm0 : z < 5*n → mm n E z = 0 := (mm_le n E z).2
            have hm2 := (mm_le n E z).1
            rcases Nat.lt_or_ge z (5*n) with h5 | h5
            · have := hm0 h5
              simp only [lv]
              split_ifs <;> first | decide | (exfalso; omega)
            · simp only [lv]
              split_ifs <;> first | decide | (exfalso; omega)
          have hnd2 : (vs.map lv).Nodup := List.Nodup.map_on (fun u hu z hz he => by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · exact key u hu z hz h he
            · exact key z hz u hu h he.symm) hnd
          have := hnd2.length_le_card
          simp at this
          omega
      · rintro ⟨vs, hnd, hlen, hlt, hadj⟩
        refine ⟨vs, hnd, hlen, fun u hu => by have := hlt u hu; omega,
          fun u hu z hz huz => ?_⟩
        rw [small_getD n bits _ hb z u (hlt z hz) huz]
        exact hadj u hu z hz huz
    · intro v hv1 hv2
      rw [big_getD n E bits hb v n (by omega) hv2 (by omega)]
      simp
      omega
