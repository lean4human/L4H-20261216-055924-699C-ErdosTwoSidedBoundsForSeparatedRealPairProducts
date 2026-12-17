import Target
import Mathlib

open Filter

private theorem exp_gap_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y - x ≤ Real.exp y - Real.exp x := by
  have h := Real.add_one_le_exp (y - x)
  have hprod := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at hprod
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (Real.one_le_exp hx))]

theorem separated_of_sidon_sums {q : ℕ} (hq : 0 < q) (s : Fin q → ℕ)
    (hs : Function.Injective s) (hb : ∀ i, s i ≤ 2 * q^2)
    (hsidon : ∀ i j k l, s i < s j → s k < s l →
      s i + s j = s k + s l → i = k ∧ j = l) :
    ∃ A : Finset ℝ, RealPairProductsSeparated (6*q) A ∧ A.card = q := by
  classical
  let D : ℝ := 2 * (q : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  let a (i : Fin q) := 2 * (q : ℝ) * Real.exp ((s i : ℝ) / D)
  have a_lt (i j : Fin q) : a i < a j ↔ s i < s j := by
    dsimp [a]
    rw [mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp, div_lt_div_iff_of_pos_right hD]
    exact_mod_cast Iff.rfl
  have ainj : Function.Injective a := by
    intro i j he
    apply hs
    exact le_antisymm (not_lt.mp fun h => (a_lt j i).2 h |>.ne he.symm)
      (not_lt.mp fun h => (a_lt i j).2 h |>.ne he)
  let A := Finset.univ.image a
  refine ⟨A, ⟨?_, ?_⟩, by simp [A, Finset.card_image_of_injective _ ainj]⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hs0 : 0 ≤ (s i : ℝ) / D := by positivity
    have hs1 : (s i : ℝ) / D ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; exact_mod_cast hb i)
    have hlo := Real.one_le_exp hs0
    have hhi := (Real.exp_le_exp.mpr hs1).trans Real.exp_one_lt_three.le
    constructor <;> dsimp [a] <;>
      push_cast <;> nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ (q : ℝ) by positivity),
        mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (q : ℝ) by positivity)]
  · intro x y z w hx hy hz hw hxy hzw hneq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
    have hne : s i + s j ≠ s k + s l := by
      intro he
      obtain ⟨rfl, rfl⟩ := hsidon i j k l ((a_lt i j).mp hxy) ((a_lt k l).mp hzw) he
      exact hneq.elim (fun h => h rfl) (fun h => h rfl)
    have hmono (i j k l : Fin q) (h : s i + s j < s k + s l) :
        1 ≤ a k * a l - a i * a j := by
      let x : ℝ := ((s i : ℝ) + s j) / D
      let y : ℝ := ((s k : ℝ) + s l) / D
      have hgap : 1 ≤ (s k : ℝ) + s l - ((s i : ℝ) + s j) := by
        have hh : s i + s j + 1 ≤ s k + s l := h
        have hcast : (s i : ℝ) + s j + 1 ≤ (s k : ℝ) + s l := by exact_mod_cast hh
        linarith
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hxy' : x ≤ y := by dsimp [x,y]; exact (div_le_div_iff_of_pos_right hD).2 (by linarith)
      have he := exp_gap_of_le hx hxy'
      have hunit : 1 / D ≤ y - x := by
        dsimp [x, y]
        rw [← sub_div]
        gcongr
      have hD' : D ≠ 0 := hD.ne'
      have hm := mul_le_mul_of_nonneg_left (hunit.trans he) hD.le
      rw [mul_one_div_cancel hD.ne'] at hm
      have ha (i j : Fin q) :
          a i * a j = 2 * D * Real.exp (((s i : ℝ) + s j) / D) := by
        rw [add_div, Real.exp_add]
        dsimp [a, D]
        ring
      rw [ha, ha]
      change 1 ≤ 2 * D * Real.exp y - 2 * D * Real.exp x
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono i j k l h).trans (by simpa only [neg_sub] using neg_le_abs (a i * a j - a k * a l))
    · exact (hmono k l i j h).trans (le_abs_self _)


private def sidonCode {q : ℕ} (i : Fin q) : ℕ := (2*q) * i.val + i.val^2 % q

private theorem sidonCode_strictMono {q : ℕ} : StrictMono (@sidonCode q) := by
  intro i j hij
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hstep : (2*q) * (i.val + 1) ≤ (2*q) * j.val :=
    Nat.mul_le_mul_left _ (show i.val + 1 ≤ j.val from hij)
  have hi := Nat.mod_lt (i.val^2) hq
  unfold sidonCode
  rw [Nat.mul_add, Nat.mul_one] at hstep
  omega

private theorem sidonCode_bound {q : ℕ} (i : Fin q) : sidonCode i ≤ 2*q^2 := by
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hstep := Nat.mul_le_mul_left (2*q) (show i.val + 1 ≤ q from i.isLt)
  rw [Nat.mul_add, Nat.mul_one] at hstep
  have hi := Nat.mod_lt (i.val^2) hq
  unfold sidonCode
  calc
    _ ≤ (2*q)*q := by omega
    _ = _ := by ring

private theorem sidonCode_sum_eq {q : ℕ} (hq : q.Prime) (hodd : 2 < q)
    (i j k l : Fin q) (hij : sidonCode i < sidonCode j) (hkl : sidonCode k < sidonCode l)
    (he : sidonCode i + sidonCode j = sidonCode k + sidonCode l) : i = k ∧ j = l := by
  let r (i : Fin q) := i.val^2 % q
  have hb (a b : Fin q) : r a + r b < 2*q :=
    by
      have ha := Nat.mod_lt (a.val^2) hq.pos
      have hb := Nat.mod_lt (b.val^2) hq.pos
      dsimp [r]
      omega
  have he' : (2*q) * (i.val + j.val) + (r i + r j) =
      (2*q) * (k.val + l.val) + (r k + r l) := by
    simpa only [Nat.mul_add, sidonCode, r, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he
  have hr : r i + r j = r k + r l := by
    have hh := congrArg (· % (2*q)) he'
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hb i j), Nat.mod_eq_of_lt (hb k l)] using hh
  have hsum : i.val + j.val = k.val + l.val :=
    Nat.eq_of_mul_eq_mul_left (show 0 < 2*q by omega) (by omega)
  letI : Fact q.Prime := ⟨hq⟩
  let a (i : Fin q) : ZMod q := i.val
  have ha (i j : Fin q) (h : a i = a j) : i = j := by
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa [a, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hv
  have hs : a i + a j = a k + a l := by
    simpa only [Nat.cast_add, a] using congrArg (fun n : ℕ => (n : ZMod q)) hsum
  have hsquares : a i^2 + a j^2 = a k^2 + a l^2 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod q)) hr
    simpa [r, a, ZMod.natCast_mod] using hh
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod q) q]
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hodd
  have hprod2 : 2 * (a i * a j - a k * a l) = 0 := by
    linear_combination (a i + a j + a k + a l) * hs - hsquares
  have hprod : a i * a j = a k * a l :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod2).resolve_left htwo)
  have hroot : (a i - a k) * (a i - a l) = 0 := by
    linear_combination a i * hs - hprod
  rcases mul_eq_zero.mp hroot with h | h
  · have hik := ha i k (sub_eq_zero.mp h)
    subst k
    exact ⟨rfl, ha j l (add_left_cancel hs)⟩
  · have hil := ha i l (sub_eq_zero.mp h)
    subst l
    have hjk := ha j k (add_left_cancel (by rw [add_comm (a i) (a k)]; exact hs))
    subst k
    exact False.elim ((lt_asymm hij) hkl)

theorem separated_at_six_mul_prime {q : ℕ} (hq : q.Prime) (hodd : 2 < q) :
    ∃ A : Finset ℝ, RealPairProductsSeparated (6*q) A ∧ A.card = q :=
  separated_of_sidon_sums hq.pos sidonCode sidonCode_strictMono.injective sidonCode_bound
    (sidonCode_sum_eq hq hodd)


private theorem eventually_small_upper (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) + C * pairProductScale n ≤ (n : ℝ) / 6 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcheb := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop
    (max 1 (12 * (Real.log 4 + 1)))
  have hpow := ((tendsto_rpow_neg_atTop (y := 1/4) (by norm_num)).comp hcast).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (12*C) by positivity))
  filter_upwards [hcheb, hlog, hpow, eventually_ge_atTop (2 : ℕ)] with n hp hl hw hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl₁ : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hl
  have hl₂ : 12 * (Real.log 4 + 1) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hl
  change (n : ℝ) ^ (-(1/4 : ℝ)) < 1 / (12*C) at hw
  have hp' : (Nat.primeCounting n : ℝ) ≤ (n : ℝ) / 12 := by
    simp only [Nat.floor_natCast] at hp
    apply hp.trans
    apply (div_le_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_right hl₂ hn'.le]
  have hs : pairProductScale n ≤ (n : ℝ) * (n : ℝ) ^ (-(1/4 : ℝ)) := by
    unfold pairProductScale
    have hf : Real.log (n : ℝ) ^ (-(3 : ℝ)/2) ≤ 1 := by
      rw [← Real.one_rpow (-(3 : ℝ)/2)]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hl₁ (by norm_num)
    calc
      _ ≤ (n : ℝ) ^ ((3 : ℝ)/4) * 1 :=
        mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hn'.le _)
      _ = _ := by
        rw [mul_one, mul_comm (n : ℝ), ← Real.rpow_add_one hn'.ne']
        norm_num
  have hw' := (lt_div_iff₀ (show 0 < 12*C by positivity)).mp hw
  have hh := mul_le_mul_of_nonneg_left hs hC.le
  nlinarith [mul_le_mul_of_nonneg_right hw'.le hn'.le]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨lower, upper, hl, hu, h⟩
  have hb := (h.and (eventually_small_upper upper (hl.trans hu)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max N 3)
  have hq' : 2 < q := lt_of_lt_of_le (by decide) ((le_max_right N 3).trans hq)
  obtain ⟨A, hA, hcard⟩ := separated_at_six_mul_prime hprime hq'
  have hn : N ≤ 6*q := by
    have := (le_max_left N 3).trans hq
    omega
  obtain ⟨hc, hbound⟩ := hN (6*q) hn
  have hc' := hc.2 A hA
  rw [hcard] at hc'
  push_cast at hbound
  linarith
