# csd-p-vs-np

**Internal Tier B Conditional Verification (`P_phys ⇒ C_math`) — Exponential–Polynomial Separation, Coprime Swarm Superadditivity, and Thermal Criticality**

> **Verification Scope Notice:** This repository is an **internal Tier B conditional** Lean 4 formalization. It does **not** claim an unconditional ZFC proof of `P ≠ NP` or `P = NP` in classical complexity theory. Instead, it certifies three concrete mathematical and conditional results in Mathlib4: (1) exponential search `2^n` strictly dominates every polynomial `C * n^d + C`, (2) pairwise-coprime capacity ensembles (`k ≥ 2`, `P i ≥ 3`) have multiplicative capacity strictly exceeding additive capacity, and (3) linear thermal cooling forces `epsilon = 0` in `BoundedConductionObserver`.

## Pinned Theorems & Exact Identifiers
- **Specification:** `CsdPVsNp/Statement.lean`
  - `PolynomialTimeBounded`, `ExponentialSearchCost`, `ExpDominatesPolyStatement`
  - `CoprimeSwarmSpec`, `SwarmCapacitySuperadditiveStatement`
  - `BoundedConductionObserver`, `ThermalCriticalityStatement`
- **Proofs:** `CsdPVsNp/TripartiteRegime.lean`
  - `nat_pow_lt_two_pow` & `exp_dominates_poly`: Proves `ExpDominatesPolyStatement` unconditionally in `ℕ` (`∀ k, ∃ N, ∀ n ≥ N, n^k < 2^n`).
  - `swarm_product_gt_sum`: Proves `SwarmCapacitySuperadditiveStatement` (`∑ i, sw.P i < ∏ i, sw.P i`) for any `CoprimeSwarmSpec k`.
  - `thermal_criticality_forces_zero` & `thermal_observer_satisfiable_at_zero`: Proves `ThermalCriticalityStatement` (`obs.epsilon = 0`) and exhibits a concrete satisfiable witness at `epsilon = 0`.

## Verification Commands
```powershell
lake build
lake env lean CsdPVsNp/TripartiteRegime.lean
```

Every theorem compiles with **zero `sorry` placeholders**, **zero custom axioms**, and **zero vacuous `fun _ => True` bypasses**, depending only on `[propext, Classical.choice, Quot.sound]`.

## Physical Embodiment & Patent Anchors
The complexity and subitizing mechanisms referenced in the broader research program are protected in their physical hardware and solver embodiments under pending U.S. patent applications assigned to **Apriority Labs LLC** (Customer No. 221399), including:
- **U.S. Provisional Patent Application No. 64/218,733** (*d-Dimensional Volumetric Homuncular Solver, Dimensional-Lifting Voronoi Salience Crossbar, and Hard-Core Metric Exclusion Engine*)
- **U.S. Provisional Patent Application No. 64/167,822** (*Universal Topological Arithmetic Logic Unit / Geometric NAND Boundary Exclusion*)
- **U.S. Provisional Patent Application No. 63/983,826** (*Hardware-Accelerated O(1) Symbolic Retrieval via Tri-Tier Salience Processing Unit Crossbars*)

Independent researchers may verify published formal certificates in non-commercial academic settings only; no commercial or production license is granted.

---

**Intellectual Property & Statutory Notice (Apriority Labs LLC):** All hardware architectures, physical substrates, non-Von Neumann SPU layouts, metamaterial configurations, and fabrication processes referenced herein are protected under pending U.S. patent applications assigned to Apriority Labs LLC (Customer No. 221399, including Non-Provisional Utility Applications 19/912,874–19/926,400 (including 19/913,212) and Provisional Applications 63/951,480–64/218,733, with unbroken statutory priority dating to December 31, 2025). All software implementations, runtime engines, codecs, and empirical harnesses remain the proprietary intellectual property and trade secrets of Apriority Labs LLC and are demonstrated publicly solely through recorded video runs and audited benchmark outputs. Any public disclosure of underlying mathematical axioms or formal Lean 4 verification certificates is provided solely for non-commercial academic verification; nothing in this publication — nor any illustrative visual widget — grants any express or implied license (for software or hardware) or discloses cleanroom fabrication parameters, proprietary tensor masks, or production source code.
