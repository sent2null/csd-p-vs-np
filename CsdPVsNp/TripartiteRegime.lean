/-
Copyright (c) 2026 Apriority Labs LLC. All rights reserved.
Non-commercial academic verification only.
Authors: David Saintloth
-/
import CsdPVsNp.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tripartite Complexity & Thermal Criticality — Tier B Formal Proofs (v3)

Proves:
1. `nat_pow_lt_two_pow` & `exp_dominates_poly`: Every exponential `2^n` search
   cost eventually strictly dominates every polynomial `C * n^d + C`.
2. `swarm_product_gt_sum`: Every `CoprimeSwarmSpec k` (`k ≥ 2`, `P i ≥ 3`)
   satisfies `∑ i, sw.P i < ∏ i, sw.P i`.
3. `thermal_criticality_forces_zero` & `thermal_observer_satisfiable_at_zero`:
   Linear cooling forces `obs.epsilon = 0` and is non-vacuously satisfiable.
-/

namespace CsdPVsNp

/-- Pure `ℕ` lemma: for every exponent `k : ℕ`, `n ^ k < 2 ^ n` for all
`n ≥ (k + 1) ^ (k + 1)`. -/
theorem nat_pow_lt_two_pow (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ k < 2 ^ n := by
  refine ⟨(k + 1) ^ (k + 1), ?_⟩
  intro n hn
  let q : ℕ := n / (k + 1)
  have hk_pos : 0 < k + 1 := Nat.succ_pos k
  have hq_ge : (k + 1) ^ k ≤ q := by
    rw [Nat.le_div_iff_mul_le hk_pos]
    calc (k + 1) ^ k * (k + 1)
        = (k + 1) ^ (k + 1) := by rw [← pow_succ]
      _ ≤ n := hn
  have hk_lt_q1 : (k + 1) ^ k < q + 1 := Nat.lt_succ_of_le hq_ge
  have hn_lt : n < (q + 1) * (k + 1) := by
    have hdiv : n < (n / (k + 1) + 1) * (k + 1) := by
      have hmod := Nat.div_add_mod n (k + 1)
      have hrem : n % (k + 1) < k + 1 := Nat.mod_lt n hk_pos
      calc n = (k + 1) * (n / (k + 1)) + n % (k + 1) := hmod.symm
        _ < (k + 1) * (n / (k + 1)) + (k + 1) := Nat.add_lt_add_left hrem _
        _ = (n / (k + 1) + 1) * (k + 1) := by ring
    exact hdiv
  have h_pow_lt : n ^ k < (q + 1) ^ (k + 1) := by
    have h1 : n ^ k ≤ ((q + 1) * (k + 1)) ^ k :=
      Nat.pow_le_pow_left (le_of_lt hn_lt) k
    have h2 : ((q + 1) * (k + 1)) ^ k = (q + 1) ^ k * (k + 1) ^ k :=
      mul_pow (q + 1) (k + 1) k
    have h3 : (q + 1) ^ k * (k + 1) ^ k < (q + 1) ^ k * (q + 1) :=
      Nat.mul_lt_mul_of_pos_left hk_lt_q1 (pow_pos (Nat.succ_pos q) k)
    have h4 : (q + 1) ^ k * (q + 1) = (q + 1) ^ (k + 1) := by
      rw [← pow_succ]
    omega
  have hq1_le_pow : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h_pow_le_exp : (q + 1) ^ (k + 1) ≤ 2 ^ n := by
    calc (q + 1) ^ (k + 1)
        ≤ (2 ^ q) ^ (k + 1) := Nat.pow_le_pow_left hq1_le_pow (k + 1)
      _ = 2 ^ (q * (k + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]
          exact Nat.mul_div_le n (k + 1))
  exact lt_of_lt_of_le h_pow_lt h_pow_le_exp

/-- **Theorem 1 (Exponential–Polynomial Separation):** Any `ExponentialSearchCost`
eventually strictly dominates any `PolynomialTimeBounded` cost function. -/
theorem exp_dominates_poly : ExpDominatesPolyStatement := by
  intro f g hf hg
  rcases hf with ⟨C, d, hbound⟩
  obtain ⟨N, hN⟩ := nat_pow_lt_two_pow (d + 1)
  refine ⟨max (2 * C + 1) N, ?_⟩
  intro n hn
  have hn_C : 2 * C + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_N : N ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := by omega
  have h_fn : f n ≤ C * n ^ d + C := hbound n
  have hnd_pos : 0 < n ^ d := pow_pos hn_pos d
  have h_poly_lt : C * n ^ d + C < n ^ (d + 1) := by
    have hC_le : C ≤ C * n ^ d := Nat.le_mul_of_pos_right C hnd_pos
    have h1 : C * n ^ d + C ≤ (2 * C) * n ^ d := by
      calc C * n ^ d + C
          ≤ C * n ^ d + C * n ^ d := Nat.add_le_add_left hC_le _
        _ = (2 * C) * n ^ d := by ring
    have h2 : (2 * C) * n ^ d < (2 * C + 1) * n ^ d :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2 * C)) hnd_pos
    have h3 : (2 * C + 1) * n ^ d ≤ n * n ^ d :=
      Nat.mul_le_mul_right (n ^ d) hn_C
    have h4 : n * n ^ d = n ^ (d + 1) := by
      rw [mul_comm, ← pow_succ]
    omega
  have h_exp : n ^ (d + 1) < 2 ^ n := hN n hn_N
  have h_gn : 2 ^ n ≤ g n := hg n
  omega

/-- Helper: For any `s : Finset (Fin k)` with `2 ≤ s.card` and `∀ i ∈ s, 3 ≤ P i`,
`∑ i ∈ s, P i < ∏ i ∈ s, P i`. -/
private lemma finset_sum_lt_prod {k : ℕ} (P : Fin k → ℕ)
    (s : Finset (Fin k)) (hs : 2 ≤ s.card) (h3 : ∀ i ∈ s, 3 ≤ P i) :
    ∑ i ∈ s, P i < ∏ i ∈ s, P i := by
  classical
  induction s using Finset.induction with
  | empty => simp at hs
  | @insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs
    have ha3 : 3 ≤ P a := h3 a (Finset.mem_insert_self a t)
    have ht3 : ∀ i ∈ t, 3 ≤ P i := fun i hi => h3 i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases ht_card : t.card ≤ 1
    · have ht1 : t.card = 1 := by omega
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp ht1
      have hb3 : 3 ≤ P b := ht3 b (Finset.mem_singleton_self b)
      simp only [Finset.sum_singleton, Finset.prod_singleton]
      nlinarith
    · have ht2 : 2 ≤ t.card := by omega
      have h_ih := ih ht2 ht3
      have ht_nonempty : t.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := ht_nonempty
      have hb3 : 3 ≤ P b := ht3 b hb
      have h_prod_ge : 3 ≤ ∏ i ∈ t, P i := by
        calc 3 ≤ P b := hb3
          _ ≤ ∏ i ∈ t, P i := Finset.single_le_prod'
              (fun i hi => by have := ht3 i hi; omega) hb
      nlinarith

/-- **Theorem 2 (Coprime Swarm Superadditivity):** For any `CoprimeSwarmSpec k`,
the multiplicative swarm capacity `∏ i, sw.P i` strictly exceeds `∑ i, sw.P i`. -/
theorem swarm_product_gt_sum : SwarmCapacitySuperadditiveStatement := by
  intro k sw
  apply finset_sum_lt_prod sw.P Finset.univ
  · simpa using sw.hk
  · intro i _
    exact sw.h_cap i

/-- Helper: For any `a > 0`, `Real.exp (a * T)` eventually exceeds `C * T + B`. -/
private lemma exists_exp_gt_linear {a C B : ℝ} (ha : 0 < a) (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ T : ℝ, 0 ≤ T ∧ C * T + B < Real.exp (a * T) := by
  let k : ℝ := max 1 ((4 * C + 4 * B + 4) / a ^ 2)
  have hk_ge_one : 1 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge_one
  refine ⟨k, le_of_lt hk_pos, ?_⟩
  let y : ℝ := (a * k) / 2
  have hexp_sq : Real.exp (a * k) = Real.exp y * Real.exp y := by
    have hsplit : a * k = y + y := by dsimp [y]; ring
    rw [hsplit, Real.exp_add]
  have hy_add_one : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hsq_le : (y + 1) * (y + 1) ≤ Real.exp (a * k) := by
    rw [hexp_sq]
    exact mul_self_le_mul_self (by positivity) hy_add_one
  have hk_bound : (4 * C + 4 * B + 4) / a ^ 2 ≤ k := le_max_right _ _
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hmul : 4 * C + 4 * B + 4 ≤ a ^ 2 * k := by
    rw [mul_comm (a ^ 2) k]
    exact (div_le_iff₀ ha2_pos).mp hk_bound
  have hlin : C * k + B < (y + 1) * (y + 1) := by
    have h1 : (y + 1) * (y + 1) = (a ^ 2 * k ^ 2) / 4 + a * k + 1 := by
      dsimp [y]; ring
    have h2 : (4 * C + 4 * B + 4) * k ≤ a ^ 2 * k ^ 2 := by
      nlinarith [hk_pos]
    have h3 : C * k + B * k + k ≤ (a ^ 2 * k ^ 2) / 4 := by linarith
    have hB_le : B ≤ B * k := le_mul_of_one_le_right hB hk_ge_one
    have ha_k_pos : 0 < a * k := mul_pos ha hk_pos
    linarith
  exact lt_of_lt_of_le hlin hsq_le

/-- **Theorem 3 (Thermal Criticality):** Deep-time persistence of any
`BoundedConductionObserver` forces `obs.epsilon = 0`. -/
theorem thermal_criticality_forces_zero : ThermalCriticalityStatement := by
  intro obs
  by_contra hne
  have heps_pos : 0 < obs.epsilon := lt_of_le_of_ne obs.epsilonNonneg (Ne.symm hne)
  have ha_pos : 0 < 2 * obs.epsilon := by linarith
  obtain ⟨T, hT_nonneg, hT_gt⟩ :=
    exists_exp_gt_linear ha_pos obs.coolingPos obs.baselineNonneg
  have hle := obs.persists T hT_nonneg
  linarith

/-- **Non-Vacuity Witness:** `BoundedConductionObserver` is inhabited at
`epsilon = 0`, `coolingRate = 1`, `baseline = 1`. -/
theorem thermal_observer_satisfiable_at_zero :
    Nonempty BoundedConductionObserver := by
  refine ⟨{
    coolingRate := 1
    coolingPos := zero_lt_one
    baseline := 1
    baselineNonneg := zero_le_one
    epsilon := 0
    epsilonNonneg := le_rfl
    persists := fun T hT => by
      simp only [mul_zero, zero_mul, Real.exp_zero]
      linarith
  }⟩

#print axioms nat_pow_lt_two_pow
#print axioms exp_dominates_poly
#print axioms swarm_product_gt_sum
#print axioms thermal_criticality_forces_zero
#print axioms thermal_observer_satisfiable_at_zero

end CsdPVsNp
