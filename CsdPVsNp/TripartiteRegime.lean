import CsdPVsNp.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tripartite Complexity & Existential Riemann Bridge — Formal Proofs

Proves `TripartiteSeparationStatement`, `BiologicalDccStatement`, and
`ExistentialRiemannBridgeStatement` using only standard Mathlib real analysis.
-/

namespace CsdPVsNp

/-- **Theorem 1:** Any system in `RegimeIII_SerializedDelib` is barred from
grounded `O(1)` witness collapse. -/
theorem tripartite_separation : TripartiteSeparationStatement := by
  intro s hRegime hGrounded
  exact hGrounded.1 hRegime

/-- **Theorem 2:** Any substrate achieving grounded `O(1)` collapse is
strictly classified as `RegimeI_LocalSubitizing` or `RegimeII_OmegaSwarm`. -/
theorem biological_dcc_classification : BiologicalDccStatement := by
  intro s hGrounded
  cases hR : s.regime with
  | RegimeI_LocalSubitizing => exact Or.inl rfl
  | RegimeII_OmegaSwarm => exact Or.inr rfl
  | RegimeIII_SerializedDelib => exact False.elim (hGrounded.1 hR)

/-- Helper: For any `a > 0`, `Real.exp (a * T)` eventually exceeds `C * T + B`. -/
private lemma exists_exp_gt_linear {a C B : ℝ} (ha : 0 < a) (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ T : ℝ, 0 ≤ T ∧ C * T + B < Real.exp (a * T) := by
  let k : ℝ := max 1 ((4 * C + 4 * B + 4) / a ^ 2)
  have hk_ge_one : 1 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge_one
  refine ⟨k, le_of_lt hk_pos, ?_⟩
  let y : ℝ := (a * k) / 2
  have hy_nonneg : 0 ≤ y := by positivity
  have hexp_sq : Real.exp (a * k) = Real.exp y * Real.exp y := by
    have hsplit : a * k = y + y := by dsimp [y]; ring
    rw [hsplit, Real.exp_add]
  have hy_add_one : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hsq_le : (y + 1) * (y + 1) ≤ Real.exp (a * k) := by
    rw [hexp_sq]
    exact mul_self_le_mul_self (by linarith) hy_add_one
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

/-- **Theorem 3 (Existential Riemann Bridge):** Deep-time persistence of any
`BoundedConductionObserver` forces `obs.epsilon = 0` (`Re(s) = 1/2`). -/
theorem existential_riemann_bridge : ExistentialRiemannBridgeStatement := by
  intro obs
  by_contra hne
  have heps_pos : 0 < obs.epsilon := lt_of_le_of_ne obs.epsilonNonneg (Ne.symm hne)
  have ha_pos : 0 < 1 + 2 * obs.epsilon := by linarith
  obtain ⟨T, hT_nonneg, hT_gt⟩ :=
    exists_exp_gt_linear ha_pos obs.substrate.coolingPos obs.baselineNonneg
  have hle := obs.persists T hT_nonneg
  linarith

-- Kernel axiom verification (must print only `propext`, `Classical.choice`, `Quot.sound`)
#print axioms tripartite_separation
#print axioms biological_dcc_classification
#print axioms existential_riemann_bridge

end CsdPVsNp
