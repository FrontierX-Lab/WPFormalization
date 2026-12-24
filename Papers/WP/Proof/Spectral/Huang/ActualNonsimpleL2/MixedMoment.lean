import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Signed

/-! The original mixed signed nonsimple second moment in Appendix T. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

open Set Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace WP.V5.NonsimpleL2
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.NonsimpleFunctional

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H)

include hcA W Slices N Top in
/-- The factorized second moment of two signed nonsimple orbital tests on
the same original WP surface, retaining every primitive repetition. -/
theorem original_nonsimple_mixed_second_moment
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (R S B C : ℝ) (hf : HuangTest f R B) (hq : HuangTest q S C) :
    (∀ᶠ m in atTop, Integrable (fun X =>
      nonsimpleOrbital (A.model (gs m) (ns m) X) f R *
        nonsimpleOrbital (A.model (gs m) (ns m) X) q S) (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m =>
      (∫ X, nonsimpleOrbital (A.model (gs m) (ns m) X) f R *
        nonsimpleOrbital (A.model (gs m) (ns m) X) q S ∂wpProbability G (gs m) (ns m)) /
          (gs m : ℝ)^2) atTop
      (𝓝 (nonsimpleFunctional M lam f R * nonsimpleFunctional M lam q S)) := by
  let Xs m := G.Moduli (gs m) (ns m) (fun _ => 0)
  let μ m := wpProbability G (gs m) (ns m)
  let F m (X : Xs m) := nonsimpleOrbital (A.model (gs m) (ns m) X) f R / (gs m : ℝ)
  let Q m (X : Xs m) := nonsimpleOrbital (A.model (gs m) (ns m) X) q S / (gs m : ℝ)
  let a := nonsimpleFunctional M lam f R
  let b := nonsimpleFunctional M lam q S
  let E m (X : Xs m) := F m X - a
  let D m (X : Xs m) := Q m X - b
  have hF := original_nonsimple_signed_l2_data A hcA W Slices M N Top gs ns hg lam hlam hd f R B hf
  have hQ := original_nonsimple_signed_l2_data A hcA W Slices M N Top gs ns hg lam hlam hd q S C hq
  have hEa := centered_abs_tendsto_of_square μ F a hF.1 hF.2
  have hDa := centered_abs_tendsto_of_square μ Q b hQ.1 hQ.2
  have hLp : ∀ᶠ m in atTop, MemLp (F m) 2 (μ m) ∧ MemLp (Q m) 2 (μ m) := by
    filter_upwards [hF.2,hQ.2] with m hFm hQm
    let : IsProbabilityMeasure (μ m) := hFm.1
    have he : MemLp (E m) 2 (μ m) :=
      (memLp_two_iff_integrable_sq (hFm.2.1.sub aestronglyMeasurable_const)).mpr hFm.2.2
    have hd₀ : MemLp (D m) 2 (μ m) :=
      (memLp_two_iff_integrable_sq (hQm.2.1.sub aestronglyMeasurable_const)).mpr hQm.2.2
    have h1 : E m + (fun _ => a) = F m := by
      funext X
      exact sub_add_cancel (F m X) a
    have h2 : D m + (fun _ => b) = Q m := by
      funext X
      exact sub_add_cancel (Q m X) b
    exact ⟨h1 ▸ he.add (memLp_const a), h2 ▸ hd₀.add (memLp_const b)⟩
  have hEq (m : ℕ) (X : Xs m) :
      F m X * Q m X =
        (nonsimpleOrbital (A.model (gs m) (ns m) X) f R *
          nonsimpleOrbital (A.model (gs m) (ns m) X) q S) / (gs m : ℝ)^2 := by
    simp only [F, Q, div_mul_div_comm, pow_two]
  constructor
  · filter_upwards [hLp, hg.eventually_ge_atTop 1] with m hm hg₁
    have hne : (gs m : ℝ) ≠ 0 := by exact_mod_cast (show gs m ≠ 0 by omega)
    refine ((hm.1.integrable_mul hm.2).mul_const ((gs m : ℝ)^2)).congr ?_
    apply Eventually.of_forall
    intro X
    change (F m X * Q m X) * (gs m : ℝ)^2 = _
    rw [hEq, div_mul_cancel₀ _ (pow_ne_zero _ hne)]
  have hMajor : Tendsto (fun m =>
      ((∫ X, (E m X)^2 ∂μ m) + (∫ X, (D m X)^2 ∂μ m)) / 2 +
        |b| * (∫ X, |E m X| ∂μ m) + |a| * (∫ X, |D m X| ∂μ m)) atTop (𝓝 0) := by
    simpa only [zero_add, zero_div, mul_zero, add_zero] using
      (((hF.1.add hQ.1).div_const 2).add (hEa.const_mul |b|)).add (hDa.const_mul |a|)
  have hLimit : Tendsto (fun m => ∫ X, F m X * Q m X ∂μ m) atTop (𝓝 (a*b)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hF.2,hQ.2,hLp,hMajor.eventually_lt_const hε] with m hFm hQm hm hM
    let : IsProbabilityMeasure (μ m) := hFm.1
    have hEi : Integrable (fun X => |E m X|) (μ m) :=
      (integral_abs_le_sqrt_second (hFm.2.1.sub aestronglyMeasurable_const) hFm.2.2).1
    have hDi : Integrable (fun X => |D m X|) (μ m) :=
      (integral_abs_le_sqrt_second (hQm.2.1.sub aestronglyMeasurable_const) hQm.2.2).1
    let U (X : Xs m) := ((E m X)^2 + (D m X)^2)/2 + |b| * |E m X| + |a| * |D m X|
    have hSq : Integrable (fun X => ((E m X)^2 + (D m X)^2)/2) (μ m) :=
      (hFm.2.2.add hQm.2.2).div_const _
    have hU : Integrable U (μ m) := (hSq.add (hEi.const_mul _)).add (hDi.const_mul _)
    have hBound (X : Xs m) : |F m X * Q m X - a*b| ≤ U X := by
      rw [show F m X * Q m X - a*b = E m X * D m X + b*E m X + a*D m X by
        dsimp only [E, D]; ring]
      calc
        _ ≤ |E m X * D m X| + |b*E m X| + |a*D m X| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ U X := by
          simp only [U, abs_mul]
          nlinarith [sq_nonneg (|E m X|-|D m X|), sq_abs (E m X), sq_abs (D m X)]
    have hProd : Integrable (fun X => F m X * Q m X) (μ m) := hm.1.integrable_mul hm.2
    have hInt : (∫ X, F m X * Q m X - a*b ∂μ m) =
        (∫ X, F m X * Q m X ∂μ m) - a*b := by
      calc
        _ = (∫ X, F m X * Q m X ∂μ m) - (∫ _ : Xs m, a*b ∂μ m) :=
          integral_sub hProd (integrable_const _)
        _ = _ := by
          have he : (∫ _ : Xs m, a*b ∂μ m) = a*b := calc
            _ = (μ m).real univ • (a*b) := MeasureTheory.integral_const (μ := μ m) (a*b)
            _ = _ := by simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact congrArg ((∫ X, F m X * Q m X ∂μ m) - ·) he
    have hUI : (∫ X, U X ∂μ m) =
        ((∫ X, (E m X)^2 ∂μ m) + (∫ X, (D m X)^2 ∂μ m))/2 +
          |b| * (∫ X, |E m X| ∂μ m) + |a| * (∫ X, |D m X| ∂μ m) := by
      have he : Integrable (fun X => |b| * |E m X|) (μ m) := hEi.const_mul _
      have hd : Integrable (fun X => |a| * |D m X|) (μ m) := hDi.const_mul _
      calc
        _ = (∫ X, ((E m X)^2 + (D m X)^2)/2 + |b| * |E m X| ∂μ m) +
            (∫ X, |a| * |D m X| ∂μ m) := integral_add (hSq.add he) hd
        _ = (∫ X, ((E m X)^2 + (D m X)^2)/2 ∂μ m) +
            (∫ X, |b| * |E m X| ∂μ m) + (∫ X, |a| * |D m X| ∂μ m) :=
          congrArg (· + (∫ X, |a| * |D m X| ∂μ m)) (integral_add hSq he)
        _ = _ := by
          rw [integral_div, show (∫ X, (E m X)^2 + (D m X)^2 ∂μ m) =
              (∫ X, (E m X)^2 ∂μ m) + (∫ X, (D m X)^2 ∂μ m) from
              integral_add hFm.2.2 hQm.2.2, integral_const_mul, integral_const_mul]
    rw [Real.dist_eq, ← hInt]
    exact (abs_integral_le_integral_abs.trans
      (integral_mono (hProd.sub (integrable_const _)).abs hU hBound)).trans_lt (hUI.symm ▸ hM)
  have hIntegral (m : ℕ) :
      (∫ X, F m X * Q m X ∂μ m) =
        (∫ X, nonsimpleOrbital (A.model (gs m) (ns m) X) f R *
          nonsimpleOrbital (A.model (gs m) (ns m) X) q S ∂μ m) / (gs m : ℝ)^2 := by
    simp_rw [hEq]
    rw [integral_div]
  exact hLimit.congr hIntegral

end WP.V5.NonsimpleL2
