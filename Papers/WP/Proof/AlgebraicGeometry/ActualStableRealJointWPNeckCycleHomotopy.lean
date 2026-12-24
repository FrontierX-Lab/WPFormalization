import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleBlend
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCoordinates
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient

/-! Equal logarithmic increments give a local homotopy through nonvanishing loops. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open WP.CircleLift WP.Topology.PlanarJordanBridge
open Surface.Sphere.Monodromy

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {g : E → ℂ}

theorem local_homotopy (hg : AnalyticAt ℂ g a) (h₀ : g a = 0) (hn : fderiv ℂ g a ≠ 0)
    {W : Set E} (hW : W ∈ 𝓝 a) :
    ∃ U ∈ 𝓝 a, ∀ (f h : ℝ → E) (F H : ℝ → ℂ),
      Continuous f → Continuous h → (∀ t, f t ∈ U) → (∀ t, h t ∈ U) →
      f 1 = f 0 → h 1 = h 0 → Continuous F → Continuous H →
      (∀ t, Complex.exp (F t) = g (f t)) → (∀ t, Complex.exp (H t) = g (h t)) →
      F 1 - F 0 = H 1 - H 0 →
      ∃ p : ℝ × ℝ → E, Continuous p ∧ (∀ u, p u ∈ W ∧ g (p u) ≠ 0) ∧
        (∀ t, p (0,t) = f t) ∧ (∀ t, p (1,t) = h t) ∧ ∀ s, p (s,1) = p (s,0) := by
  obtain ⟨T,R,r,hr,hU,hR⟩ := section_coordinates hg h₀ hn hW
  refine ⟨_,hU,?_⟩
  intro f h F H hf hh hfu hhu hf' hh' hF hH he he' hd
  let A (p : ℝ × ℝ) := Complex.exp ((1 - clamp p.1) • F p.2 + clamp p.1 • H p.2)
  let B (p : ℝ × ℝ) := (1 - clamp p.1) • T (f p.2) + clamp p.1 • T (h p.2)
  have hTf : Continuous (T ∘ f) := continuous_iff_continuousAt.mpr fun x =>
    (hfu x).1.comp hf.continuousAt
  have hTh : Continuous (T ∘ h) := continuous_iff_continuousAt.mpr fun x =>
    (hhu x).1.comp hh.continuousAt
  have hc := clamp_continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hA : Continuous A := Complex.continuous_exp.comp
    (((continuous_const.sub hc).smul (hF.comp continuous_snd)).add
      (hc.smul (hH.comp continuous_snd)))
  have hB : Continuous B :=
    ((continuous_const.sub hc).smul (hTf.comp continuous_snd)).add
      (hc.smul (hTh.comp continuous_snd))
  let q := fun p => (A p,B p)
  have hm (p) : q p ∈ ball (0 : ℂ) r ×ˢ ball a r := by
    refine ⟨exp_blend hr _ ?_ ?_,?_⟩
    · rw [he]; exact (hfu _).2.1
    · rw [he']; exact (hhu _).2.1
    exact (convex_ball _ _) (hfu _).2.2.1 (hhu _).2.2.1
      (sub_nonneg.mpr (clamp_mem p.1).2) (clamp_mem p.1).1 (sub_add_cancel 1 _)
  refine ⟨R ∘ q,continuous_iff_continuousAt.mpr fun p =>
    (hR _ (hm p)).1.comp (hA.prodMk hB).continuousAt,?_,?_,?_,?_⟩
  · intro p
    exact ⟨(hR _ (hm p)).2.1,((hR _ (hm p)).2.2).trans_ne (Complex.exp_ne_zero _)⟩
  · intro t
    simpa [q,A,B,clamp,he] using (hfu t).2.2.2
  · intro t
    simpa [q,A,B,clamp,he'] using (hhu t).2.2.2
  intro s
  have h1 : F 1 = F 0 + (H 1 - H 0) := by rw [← hd]; abel
  have h2 : Complex.exp (H 1 - H 0) = 1 := by
    rw [Complex.exp_sub,he',he',hh',div_self (by rw [← he']; exact Complex.exp_ne_zero _)]
  have h3 : (1 - clamp s) • F 1 + clamp s • H 1 =
      ((1 - clamp s) • F 0 + clamp s • H 0) + (H 1 - H 0) := by
    rw [h1]
    simp only [sub_smul,smul_sub,smul_add,one_smul]
    abel
  have ha : A (s,1) = A (s,0) := by
    dsimp only [A]
    rw [h3,Complex.exp_add,h2,mul_one]
  simp only [Function.comp_apply,q,ha,B,hf',hh']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
