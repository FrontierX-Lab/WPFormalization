/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableSectorGeometry

/-! Actual canonical Laplace analyticity and decay on the closed stable wedge. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel

lemma nativeTaylorPolynomial_three_zero (z : ℂ) : nativeTaylorPolynomial 3 z = 0 := by
  rcases coefficient_initial with ⟨h1, h2, _⟩
  simp [nativeTaylorPolynomial, Finset.sum_range_succ, coefficient_zero, h1, h2]

/-- This is the actual same-side principal ray, with its genuine unit normalization. -/
def stablePrincipalRay (s : Side) : PrincipalLaplaceRay (-sideSign s) :=
  ⟨⟨stableBorelDirection s, stableBorelDirection_norm s,
    stableBorelDirection_signed s⟩, by rw [stableBorelDirection_re]; positivity⟩

lemma stableWedge_principal_mem {s : Side} {z : ℂ}
    (hd : z ∈ nativeLaplaceDomain (stableBorelDirection s)) :
    z ∈ principalLaplaceDomain (-sideSign s) := by
  exact mem_iUnion.mpr ⟨stablePrincipalRay s, hd⟩

/-- A genuine estimate for the already constructed actual native solution,
including the selected anti-Stokes boundary, with no decay hypothesis added. -/
theorem actualNativeSolution_closed_wedge (s : Side) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R) ∧
      ∀ z ∈ stableWedge s R,
        ‖actualNativeSolution s z‖ ≤ C * Real.rpow ‖z‖ (-4) := by
  have hc : 0 < 1 / (2 * Real.sqrt 5) := by positivity
  obtain ⟨C, R, hC, hR, hwatson⟩ := nativeLaplace_uniform_cone_watson 3
    (stableBorelDirection_norm s) (stableBorelDirection_im_ne_zero s) hc
  have hdom (z : ℂ) (hz : z ∈ stableWedge s R) :
      z ∈ nativeLaplaceDomain (stableBorelDirection s) :=
    (hwatson ‖z‖ hz.2.2 z (stableWedge_convergence_cone hz)).1
  refine ⟨C, R, hC, hR, ?_, ?_⟩
  · intro z hz
    exact actualNativeSolution_analytic s z (stableWedge_principal_mem (hdom z hz))
  · intro z hz
    have hbound := (hwatson ‖z‖ hz.2.2 z (stableWedge_convergence_cone hz)).2
    rw [nativeTaylorPolynomial_three_zero, sub_zero] at hbound
    rw [actualNativeSolution_eq_laplace s (stableWedge_principal_mem (hdom z hz)),
      gluedNativeLaplace_eq_on_ray (nativeBorelSide_abs s)
        (stablePrincipalRay s).val (hdom z hz)]
    exact hbound

/-- Enlarging the radius preserves the same concrete estimates and analyticity. -/
lemma stableWedge_mono (s : Side) {R S : ℝ} (hRS : R ≤ S) :
    stableWedge s S ⊆ stableWedge s R := by
  intro z hz
  exact ⟨hz.1, hz.2.1, hRS.trans hz.2.2⟩

end WP.Analysis.PainleveSectorStable
