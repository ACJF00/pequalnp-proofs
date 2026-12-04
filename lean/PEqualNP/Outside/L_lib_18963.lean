import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18963_aux

def tbl : List ℕ :=
 [70079485200 + 37178870280 * 2 ^ 41,
  35724071936 + 675973648 * 2 ^ 41,
  77603082512 + 36649928776 * 2 ^ 41,
  43247669248 + 147032144 * 2 ^ 41,
  70364710160 + 37078189576 * 2 ^ 41,
  36009296896 + 575292944 * 2 ^ 41,
  77888307472 + 36549248072 * 2 ^ 41,
  43532894208 + 46351440 * 2 ^ 41,
  86976267536 + 37061657128 * 2 ^ 41,
  52620854272 + 558760496 * 2 ^ 41,
  94499864848 + 36532715624 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  81613359376 + 36785160392 * 2 ^ 41,
  47257946112 + 282263760 * 2 ^ 41,
  317840359584 + 21487616082 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  73300187408 + 36910958728 * 2 ^ 41,
  38944774144 + 408062096 * 2 ^ 41,
  86471917840 + 36557833256 * 2 ^ 41,
  52116504576 + 54936624 * 2 ^ 41,
  73585412368 + 36810278024 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  309812412576 + 21512733714 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  90196969744 + 36793745576 * 2 ^ 41,
  55841556480 + 290848944 * 2 ^ 41,
  326423969952 + 21496201266 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  313537464480 + 21748646034 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  276237915296 + 22146484738 * 2 ^ 41,
  18827232256 + 588006944 * 2 ^ 41,
  283761512608 + 21617543234 * 2 ^ 41,
  26350829568 + 59065440 * 2 ^ 41,
  276523140256 + 22045804034 * 2 ^ 41,
  13464324096 + 311510208 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  293134697632 + 22029271586 * 2 ^ 41,
  30075881472 + 294977760 * 2 ^ 41,
  300658294944 + 21500330082 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  287771789472 + 21752774850 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  279458617504 + 21878573186 * 2 ^ 41,
  22047934464 + 320095392 * 2 ^ 41,
  292630347936 + 21525447714 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  279743842464 + 21777892482 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41,
  0 + 0 * 2 ^ 41]

def code (x1 x2 x3 x4 x5 x6 : Bool) : ℕ :=
  x1.toNat + 2 * x2.toNat + 4 * x3.toNat + 8 * x4.toNat + 16 * x5.toNat + 32 * x6.toNat

def cidx (c : Fin 4 → Fin 3) : ℕ :=
  27 * (c 0).val + 9 * (c 1).val + 3 * (c 2).val + (c 3).val

def W (x1 x2 x3 x4 x5 x6 : Bool) (c : Fin 4 → Fin 3) : ℕ :=
  (tbl.getD (code x1 x2 x3 x4 x5 x6) 0 / 2 ^ cidx c) % 2

def B6 (x1 x2 x3 x4 x5 x6 : Bool) (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 => x1 | 1, 0 => x1 | 0, 2 => x2 | 2, 0 => x2 | 0, 3 => x3 | 3, 0 => x3
  | 1, 2 => x4 | 2, 1 => x4 | 1, 3 => x5 | 3, 1 => x5 | 2, 3 => x6 | 3, 2 => x6
  | _, _ => false

def extn (g : Fin 3 → Fin 4) (pat : Fin 3 → Fin 3) (x : Fin 3) : Fin 4 → Fin 3 :=
  fun v => if g 0 = v then pat 0 else if g 1 = v then pat 1 else if g 2 = v then pat 2 else x

def R (A : Fin 4 → Fin 4 → Prop) [DecidableRel A] (g : Fin 3 → Fin 4) (pat : Fin 3 → Fin 3) : ℕ :=
  if ∃ i j : Fin 3, A (g i) (g j) ∧ pat i = pat j then 0
  else if ∀ i j : Fin 3, ¬A (g i) (g j) then
    if pat 0 = pat 1 ∧ pat 1 = pat 2 then 0
    else if pat 0 ≠ pat 1 ∧ pat 1 ≠ pat 2 ∧ pat 0 ≠ pat 2 then 0
    else 1
  else if ∃ k : Fin 3, ∀ i : Fin 3, i ≠ k → A (g k) (g i) then
    if ∀ i j : Fin 3, (∃ k : Fin 3, A (g k) (g i) ∧ A (g k) (g j)) → pat i = pat j then 1
    else 2
  else 1

def RQ (A : Fin 4 → Fin 4 → Prop) [DecidableRel A] (g : Fin 3 → Fin 4) (pat : Fin 3 → Fin 3) : ℚ :=
  if ∃ i j : Fin 3, A (g i) (g j) ∧ pat i = pat j then 0
  else if ∀ i j : Fin 3, ¬A (g i) (g j) then
    if pat 0 = pat 1 ∧ pat 1 = pat 2 then 0
    else if pat 0 ≠ pat 1 ∧ pat 1 ≠ pat 2 ∧ pat 0 ≠ pat 2 then 0
    else (1 : ℚ) / 18
  else if ∃ k : Fin 3, ∀ i : Fin 3, i ≠ k → A (g k) (g i) then
    if ∀ i j : Fin 3, (∃ k : Fin 3, A (g k) (g i) ∧ A (g k) (g j)) → pat i = pat j then (1 : ℚ) / 18
    else (1 : ℚ) / 9
  else (1 : ℚ) / 18

theorem RQ_eq (A : Fin 4 → Fin 4 → Prop) [DecidableRel A] (g : Fin 3 → Fin 4) (pat : Fin 3 → Fin 3) :
    RQ A g pat = (R A g pat : ℚ) / 18 := by
  unfold RQ R
  split_ifs <;> norm_num

def Valid (x1 x2 x3 x4 x5 x6 : Bool) : Prop :=
  (∀ p q r : Fin 4, ¬(B6 x1 x2 x3 x4 x5 x6 p q = true ∧ B6 x1 x2 x3 x4 x5 x6 q r = true ∧
      B6 x1 x2 x3 x4 x5 x6 r p = true)) ∧
  (∀ p q r s : Fin 4, p ≠ r → q ≠ s → ¬(B6 x1 x2 x3 x4 x5 x6 p q = true ∧
      B6 x1 x2 x3 x4 x5 x6 q r = true ∧ B6 x1 x2 x3 x4 x5 x6 r s = true ∧
      B6 x1 x2 x3 x4 x5 x6 s p = true))

instance (x1 x2 x3 x4 x5 x6 : Bool) : Decidable (Valid x1 x2 x3 x4 x5 x6) := by
  unfold Valid; infer_instance

def Chk (x1 x2 x3 x4 x5 x6 : Bool) : Prop :=
  (∑ k : Fin (3 ^ 4), W x1 x2 x3 x4 x5 x6 (finFunctionFinEquiv.symm k) = 18) ∧
  (∀ c0 c1 c2 c3 : Fin 3, ∀ u v : Fin 4, B6 x1 x2 x3 x4 x5 x6 u v = true →
      (![c0, c1, c2, c3] : Fin 4 → Fin 3) u = (![c0, c1, c2, c3] : Fin 4 → Fin 3) v →
      W x1 x2 x3 x4 x5 x6 ![c0, c1, c2, c3] = 0) ∧
  (∀ g0 g1 g2 : Fin 4, ∀ p0 p1 p2 : Fin 3, g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
      W x1 x2 x3 x4 x5 x6 (extn ![g0, g1, g2] ![p0, p1, p2] 0) +
      W x1 x2 x3 x4 x5 x6 (extn ![g0, g1, g2] ![p0, p1, p2] 1) +
      W x1 x2 x3 x4 x5 x6 (extn ![g0, g1, g2] ![p0, p1, p2] 2) =
      R (fun u v => B6 x1 x2 x3 x4 x5 x6 u v = true) ![g0, g1, g2] ![p0, p1, p2])

instance (x1 x2 x3 x4 x5 x6 : Bool) : Decidable (Chk x1 x2 x3 x4 x5 x6) := by
  unfold Chk; infer_instance

set_option maxHeartbeats 0 in
theorem chk_all : ∀ x1 x2 x3 x4 x5 x6 : Bool, Valid x1 x2 x3 x4 x5 x6 → Chk x1 x2 x3 x4 x5 x6 := by
  intro x1 x2 x3 x4 x5 x6
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> decide +kernel

theorem pig : ∀ a b c m v : Fin 4, a ≠ b → a ≠ c → b ≠ c → a ≠ m → b ≠ m → c ≠ m →
    a ≠ v → b ≠ v → c ≠ v → m = v := by decide

theorem red (f : (Fin 4 → Fin 3) → ℚ) (ι : Fin 3 ↪ Fin 4) (pat : Fin 3 → Fin 3) :
    ((Finset.univ : Finset (Fin 4 → Fin 3)).filter (fun c => ∀ i : Fin 3, c (ι i) = pat i)).sum f =
      ∑ x : Fin 3, f (extn ι pat x) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, ι i ≠ m := by
    by_contra h
    push_neg at h
    have := Fintype.card_le_of_surjective ι h
    simp at this
  have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
  have h02 : ι 0 ≠ ι 2 := ι.injective.ne (by decide)
  have h12 : ι 1 ≠ ι 2 := ι.injective.ne (by decide)
  have hinj : Function.Injective (extn ι pat) := by
    intro x y hxy
    have := congrFun hxy m
    simpa [extn, hm] using this
  have himg : ∑ x ∈ (Finset.univ : Finset (Fin 3)).image (extn ι pat), f x =
      ∑ x : Fin 3, f (extn ι pat x) :=
    Finset.sum_image (by intro x _ y _ h; exact hinj h)
  rw [← himg]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hc
    refine ⟨c m, funext fun v => ?_⟩
    simp only [extn]
    split_ifs with h0 h1 h2
    · rw [← h0, hc]
    · rw [← h1, hc]
    · rw [← h2, hc]
    · rw [pig _ _ _ _ _ h01 h02 h12 (hm 0) (hm 1) (hm 2) h0 h1 h2]
  · rintro ⟨x, rfl⟩ i
    fin_cases i <;> simp [extn, h01, h02, h12]

theorem core (x1 x2 x3 x4 x5 x6 : Bool) (hv : Valid x1 x2 x3 x4 x5 x6) :
    ∃ μ : (Fin 4 → Fin 3) → ℚ,
    (∀ c : Fin 4 → Fin 3, 0 ≤ μ c) ∧
    (Finset.univ : Finset (Fin 4 → Fin 3)).sum μ = 1 ∧
    (∀ (c : Fin 4 → Fin 3) (u v : Fin 4), B6 x1 x2 x3 x4 x5 x6 u v = true → c u = c v → μ c = 0) ∧
    (∀ (ι : Fin 3 ↪ Fin 4) (pat : Fin 3 → Fin 3),
      ((Finset.univ : Finset (Fin 4 → Fin 3)).filter (fun c => ∀ i : Fin 3, c (ι i) = pat i)).sum μ =
        RQ (fun u v => B6 x1 x2 x3 x4 x5 x6 u v = true) ι pat) := by
  obtain ⟨hsum, hprop, hmarg⟩ := chk_all x1 x2 x3 x4 x5 x6 hv
  refine ⟨fun c => (W x1 x2 x3 x4 x5 x6 c : ℚ) / 18, ?_, ?_, ?_, ?_⟩
  · intro c; positivity
  · rw [← Finset.sum_div, ← Nat.cast_sum,
      ← Equiv.sum_comp finFunctionFinEquiv.symm (W x1 x2 x3 x4 x5 x6), hsum]
    norm_num
  · intro c u v huv hc
    have hx : c = ![c 0, c 1, c 2, c 3] := by
      funext i; fin_cases i <;> rfl
    have h0 := hprop (c 0) (c 1) (c 2) (c 3) u v huv (by rw [← hx]; exact hc)
    show (W x1 x2 x3 x4 x5 x6 c : ℚ) / 18 = 0
    rw [hx, h0]; simp
  · intro ι pat
    rw [red, Fin.sum_univ_three, RQ_eq]
    have hg : (⇑ι) = ![ι 0, ι 1, ι 2] := by
      funext i; fin_cases i <;> rfl
    have hp : pat = ![pat 0, pat 1, pat 2] := by
      funext i; fin_cases i <;> rfl
    have h := hmarg (ι 0) (ι 1) (ι 2) (pat 0) (pat 1) (pat 2)
      (ι.injective.ne (by decide)) (ι.injective.ne (by decide)) (ι.injective.ne (by decide))
    rw [← hg, ← hp] at h
    rw [← h]
    push_cast
    ring

end PEqualNP.Outside.L_lib_18963_aux

open PEqualNP.Outside.L_lib_18963_aux in
theorem PEqualNP.Outside.L_lib_18963 : ∀ (adj : Fin 4 → Fin 4 → Prop) [DecidableRel adj],
  (∀ u : Fin 4, ¬adj u u) →
  (∀ u v : Fin 4, adj u v → adj v u) →
  (∀ a b c : Fin 4, ¬(adj a b ∧ adj b c ∧ adj c a)) →
  (∀ a b c d : Fin 4, a ≠ c → b ≠ d → ¬(adj a b ∧ adj b c ∧ adj c d ∧ adj d a)) →
  ∃ μ : (Fin 4 → Fin 3) → ℚ,
    (∀ c : Fin 4 → Fin 3, 0 ≤ μ c) ∧
    (Finset.univ : Finset (Fin 4 → Fin 3)).sum μ = 1 ∧
    (∀ (c : Fin 4 → Fin 3) (u v : Fin 4), adj u v → c u = c v → μ c = 0) ∧
    (∀ (ι : Fin 3 ↪ Fin 4) (pat : Fin 3 → Fin 3),
      ((Finset.univ : Finset (Fin 4 → Fin 3)).filter (fun c => ∀ i : Fin 3, c (ι i) = pat i)).sum μ =
        if ∃ i j : Fin 3, adj (ι i) (ι j) ∧ pat i = pat j then 0
        else if ∀ i j : Fin 3, ¬adj (ι i) (ι j) then
          if pat 0 = pat 1 ∧ pat 1 = pat 2 then 0
          else if pat 0 ≠ pat 1 ∧ pat 1 ≠ pat 2 ∧ pat 0 ≠ pat 2 then 0
          else (1 : ℚ) / 18
        else if ∃ k : Fin 3, ∀ i : Fin 3, i ≠ k → adj (ι k) (ι i) then
          if ∀ i j : Fin 3, (∃ k : Fin 3, adj (ι k) (ι i) ∧ adj (ι k) (ι j)) → pat i = pat j then (1 : ℚ) / 18
          else (1 : ℚ) / 9
        else (1 : ℚ) / 18) := by
  intro adj inst hirr hsym htri hc4
  have h10 : adj 1 0 ↔ adj 0 1 := ⟨hsym 1 0, hsym 0 1⟩
  have h20 : adj 2 0 ↔ adj 0 2 := ⟨hsym 2 0, hsym 0 2⟩
  have h30 : adj 3 0 ↔ adj 0 3 := ⟨hsym 3 0, hsym 0 3⟩
  have h21 : adj 2 1 ↔ adj 1 2 := ⟨hsym 2 1, hsym 1 2⟩
  have h31 : adj 3 1 ↔ adj 1 3 := ⟨hsym 3 1, hsym 1 3⟩
  have h32 : adj 3 2 ↔ adj 2 3 := ⟨hsym 3 2, hsym 2 3⟩
  have key : adj = fun u v => B6 (decide (adj 0 1)) (decide (adj 0 2)) (decide (adj 0 3))
      (decide (adj 1 2)) (decide (adj 1 3)) (decide (adj 2 3)) u v = true := by
    funext u v
    apply propext
    fin_cases u <;> fin_cases v <;> simp [B6, hirr, h10, h20, h30, h21, h31, h32]
  generalize decide (adj 0 1) = x1 at key
  generalize decide (adj 0 2) = x2 at key
  generalize decide (adj 0 3) = x3 at key
  generalize decide (adj 1 2) = x4 at key
  generalize decide (adj 1 3) = x5 at key
  generalize decide (adj 2 3) = x6 at key
  subst key
  obtain rfl : inst = fun u v => instDecidableEqBool _ _ := Subsingleton.elim _ _
  exact core x1 x2 x3 x4 x5 x6 ⟨htri, hc4⟩
