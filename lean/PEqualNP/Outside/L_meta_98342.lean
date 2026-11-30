import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98342_aux
open PEqualNP.CircuitLowerBounds

def gw (n k : ℕ) : ℕ := if k = 0 then 1 else n + 3 * (k - 1) + 1
def pw (n k : ℕ) : ℕ := if k = 0 then 2 else n + 3 * (k - 1) + 2

def blk (n k : ℕ) : List Gate :=
  [⟨GateOp.and, [2 * k + 4, gw n k]⟩, ⟨GateOp.or, [2 * k + 3, n + 3 * k]⟩,
    ⟨GateOp.and, [2 * k + 4, pw n k]⟩]

def gs (n : ℕ) : ℕ → List Gate
  | 0 => []
  | k + 1 => gs n k ++ blk n k

def circ (m : ℕ) : Circuit :=
  ⟨gs (2 * m + 1) (m - 1) ++ [⟨GateOp.and, [0, pw (2 * m + 1) (m - 1)]⟩,
    ⟨GateOp.or, [gw (2 * m + 1) (m - 1), 2 * m + 1 + 3 * (m - 1)]⟩],
    2 * m + 1 + 3 * (m - 1) + 1⟩

def Gv (l : List Bool) : ℕ → Bool
  | 0 => l.getD 1 false
  | k + 1 => l.getD (2 * k + 3) false || (l.getD (2 * k + 4) false && Gv l k)

def Pv (l : List Bool) : ℕ → Bool
  | 0 => l.getD 2 false
  | k + 1 => l.getD (2 * k + 4) false && Pv l k

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem gd_app (w t : List Bool) (i : ℕ) (h : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_last (w : List Bool) (a : Bool) (i : ℕ) (h : i = w.length) :
    (w ++ [a]).getD i false = a := by
  subst h; simp [List.getD_eq_getElem?_getD]

theorem len_gs (n k : ℕ) : (gs n k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gs, blk, ih]; omega

theorem mono_gs (n k : ℕ) (hn : 0 < n) : ∀ g ∈ gs n k, (g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
    g.inputs.length ≤ 2) ∧ ∀ i ∈ g.inputs, i ≠ 0 := by
  induction k with
  | zero => simp [gs]
  | succ k ih =>
    intro g hg
    simp only [gs, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · simp [blk] at hg
      have e1 : gw n k ≠ 0 := by unfold gw; split_ifs <;> omega
      have e2 : pw n k ≠ 0 := by unfold pw; split_ifs <;> omega
      rcases hg with rfl | rfl | rfl <;> refine ⟨⟨by simp, by simp⟩, ?_⟩ <;> intro i hi <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
        rcases hi with rfl | rfl <;> first | omega | exact e1 | exact e2

theorem wires_gs (l : List Bool) (k : ℕ) (hk : 2 * k + 3 ≤ l.length) :
    ((gs l.length k).foldl stp l).length = l.length + 3 * k ∧
    (∀ i < l.length, ((gs l.length k).foldl stp l).getD i false = l.getD i false) ∧
    ((gs l.length k).foldl stp l).getD (gw l.length k) false = Gv l k ∧
    ((gs l.length k).foldl stp l).getD (pw l.length k) false = Pv l k := by
  induction k with
  | zero => simp [gs, gw, pw, Gv, Pv]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    set n := l.length with hn
    set w := (gs n k).foldl stp l with hw
    have hgw : gw n k < w.length := by rw [h1]; simp [gw]; split_ifs <;> omega
    have hpw : pw n k < w.length := by rw [h1]; simp [pw]; split_ifs <;> omega
    have hb : 2 * k + 4 < w.length := by omega
    have ha : 2 * k + 3 < w.length := by omega
    have e : (gs n (k + 1)).foldl stp l =
        ((w ++ [w.getD (2 * k + 4) false && w.getD (gw n k) false]) ++
          [w.getD (2 * k + 3) false || (w.getD (2 * k + 4) false &&
            w.getD (gw n k) false)]) ++
          [w.getD (2 * k + 4) false && w.getD (pw n k) false] := by
      simp only [gs, List.foldl_append, ← hw]
      simp only [blk, List.foldl, stp, List.map, GateOp.eval]
      have q1 : ∀ t : List Bool, (w ++ t).getD (2 * k + 4) false = w.getD (2 * k + 4) false :=
        fun t => gd_app _ _ _ hb
      have q2 : ∀ t : List Bool, (w ++ t).getD (2 * k + 3) false = w.getD (2 * k + 3) false :=
        fun t => gd_app _ _ _ ha
      have q4 : ∀ t : List Bool, (w ++ t).getD (pw n k) false = w.getD (pw n k) false :=
        fun t => gd_app _ _ _ hpw
      have q6 : ∀ a : Bool, (w ++ [a]).getD (n + 3 * k) false = a :=
        fun a => gd_last _ _ _ (by omega)
      simp only [List.append_assoc, q1, q2, q4, q6]
      simp
    rw [e]
    refine ⟨by simp [h1]; omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [gd_app _ _ _ (by simp; omega), gd_app _ _ _ (by simp; omega),
        gd_app _ _ _ (by omega), h2 i hi]
    · rw [show gw n (k + 1) = w.length + 1 by simp [gw, h1],
        gd_app _ _ _ (by simp), gd_last _ _ _ (by simp)]
      rw [h2 _ (by omega), h2 _ (by omega), h3]; rfl
    · rw [show pw n (k + 1) = w.length + 2 by simp [pw, h1],
        gd_last _ _ _ (by simp)]
      rw [h2 _ (by omega), h4]; rfl

theorem fold_F (l : List Bool) (k : ℕ) (x : Bool) :
    (List.range (k + 1)).foldl (fun acc j => l.getD (2 * j + 1) false ||
      (l.getD (2 * j + 2) false && acc)) x = (Gv l k || (Pv l k && x)) := by
  induction k with
  | zero => simp [Gv, Pv]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl, Gv, Pv]
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) + 2 = 2 * k + 4 by ring]
    cases l.getD (2 * k + 3) false <;> cases l.getD (2 * k + 4) false <;> cases Gv l k <;>
      cases Pv l k <;> cases x <;> rfl

theorem Gv_set (l : List Bool) (k : ℕ) : Gv (l.set 0 false) k = Gv l k := by
  induction k with
  | zero => simp [Gv, List.getD_eq_getElem?_getD, List.getElem?_set_ne]
  | succ k ih => simp [Gv, ih, List.getD_eq_getElem?_getD, List.getElem?_set_ne]

theorem Pv_set (l : List Bool) (k : ℕ) : Pv (l.set 0 false) k = Pv l k := by
  induction k with
  | zero => simp [Pv, List.getD_eq_getElem?_getD, List.getElem?_set_ne]
  | succ k ih => simp [Pv, ih, List.getD_eq_getElem?_getD, List.getElem?_set_ne]

end PEqualNP.Outside.L_meta_98342_aux

open PEqualNP.Outside.L_meta_98342_aux PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_98342 : ∀ m : ℕ, 1 ≤ m → let F : List Bool → Bool := fun l => (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 3 * m - 1 ∧ (∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 2 * m + 1 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 2 * m + 1 → w ≠ 0) ∧ (2 * m + 1 ≤ w → ∀ g ∈ C.gates[w - (2 * m + 1)]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin (2 * m + 1) → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) := by
  intro m hm F
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hF : ∀ l : List Bool, F l = (Gv l k || (Pv l k && l.getD 0 false)) := fun l => fold_F l k _
  have hsz : (circ (k + 1)).size = 3 * k + 2 := by
    simp [circ, PEqualNP.CircuitLowerBounds.Circuit.size, len_gs]
  have hwires : ∀ l : List Bool, l.length = 2 * (k + 1) + 1 →
      (circ (k + 1)).wires l = stp (stp ((gs l.length k).foldl stp l)
        ⟨GateOp.and, [0, pw (2 * (k + 1) + 1) k]⟩)
        ⟨GateOp.or, [gw (2 * (k + 1) + 1) k, 2 * (k + 1) + 1 + 3 * k]⟩ := by
    intro l hl
    simp only [PEqualNP.CircuitLowerBounds.Circuit.wires, circ, List.foldl_append, hl]
    rfl
  refine ⟨circ (k + 1), gw (2 * (k + 1) + 1) k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [circ, List.mem_append] at hg
    rcases hg with hg | hg
    · exact (mono_gs _ _ (by omega) g hg).1
    · simp at hg
      rcases hg with rfl | rfl <;> simp
  · rw [hsz]; omega
  · intro x
    set l := List.ofFn x
    have hl : l.length = 2 * (k + 1) + 1 := by simp only [l, List.length_ofFn]
    obtain ⟨h1, h2, h3, h4⟩ := wires_gs l k (by omega)
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, hwires l hl]
    rw [hF]
    set w := (gs l.length k).foldl stp l
    have hpw : pw l.length k < w.length := by rw [h1]; simp [pw]; split_ifs <;> omega
    have hgw : gw l.length k < w.length := by rw [h1]; simp [gw]; split_ifs <;> omega
    simp only [stp, List.map, GateOp.eval, circ]
    rw [← hl, gd_last _ _ _ (by simp [h1]), gd_app _ _ _ hgw,
      gd_last _ _ _ (by simp [h1]), h3]
    rw [h4, h2 0 (by omega)]
    cases Gv l k <;> cases Pv l k <;> cases l.getD 0 false <;> rfl
  · rw [hsz]; unfold gw; split_ifs <;> omega
  · refine ⟨{w | w ≠ 0 ∧ w < 2 * (k + 1) + 1 + 3 * k}, ?_, ?_⟩
    · show gw _ k ≠ 0 ∧ gw _ k < _
      unfold gw; split_ifs <;> omega
    · intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      refine ⟨fun _ => hw.1, fun hw2 g hg i hi hiw => ⟨?_, by omega⟩⟩
      have ht : w - (2 * (k + 1) + 1) < (gs (2 * (k + 1) + 1) k).length := by
        rw [len_gs]; omega
      simp only [circ, Nat.add_sub_cancel] at hg
      rw [List.getElem?_append_left ht] at hg
      exact (mono_gs _ _ (by omega) g (List.mem_of_getElem? hg)).2 i hi
  · intro x
    set l := List.ofFn x
    have hl : l.length = 2 * (k + 1) + 1 := by simp only [l, List.length_ofFn]
    obtain ⟨h1, h2, h3, h4⟩ := wires_gs l k (by omega)
    rw [hwires l hl, hF, Gv_set, Pv_set]
    set w := (gs l.length k).foldl stp l
    have hgw : gw l.length k < w.length := by rw [h1]; simp [gw]; split_ifs <;> omega
    simp only [stp]
    rw [← hl, gd_app _ _ _ (by simp; omega), gd_app _ _ _ hgw, h3]
    have : (l.set 0 false).getD 0 false = false := by
      simp [List.getD_eq_getElem?_getD, hl]
    rw [this]; cases Gv l k <;> cases Pv l k <;> rfl
