import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CompactCylinderFTC
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The signed local boundary flux across an oriented coordinate side.
The original boundary line is traversed in the positive horizontal direction. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

private theorem hasCompactSupport_horizontal_slice {g : ℝ × ℝ → ℝ}
    (hg : HasCompactSupport g) (s : ℝ) : HasCompactSupport (fun t : ℝ => g (t,s)) := by
  have hK : IsCompact (Prod.fst '' tsupport g) := hg.image continuous_fst
  have hs : support (fun t : ℝ => g (t,s)) ⊆ Prod.fst '' tsupport g := by
    intro t ht
    exact ⟨(t,s),subset_tsupport g ht,rfl⟩
  exact hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs hK.isClosed)

/-- For a compactly supported smooth one-form on the coordinate plane,
Stokes on the upper side gives the signed primitive on its boundary.
The lower side receives the reverse sign by orientation. -/
theorem oriented_upper_side_stokes (A B : ℝ × ℝ → ℝ) (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) (hAS : HasCompactSupport A) (hBS : HasCompactSupport B) :
    (∫ p in (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
      fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)) = ∫ t : ℝ, A (t,0) := by
  let DA (p : ℝ × ℝ) := fderiv ℝ A p (0,1)
  let DB (p : ℝ × ℝ) := fderiv ℝ B p (1,0)
  let H := (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  have hMeasure : (volume : Measure (ℝ × ℝ)).restrict H = volume.prod (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp only [H]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  have hIA : IntegrableOn DA H :=
    ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.integrable_of_hasCompactSupport
      (hAS.fderiv_apply ℝ (0,1))).integrableOn
  have hIB : IntegrableOn DB H :=
    ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.integrable_of_hasCompactSupport
      (hBS.fderiv_apply ℝ (1,0))).integrableOn
  have hAngular (t : ℝ) : (∫ s in Ioi (0 : ℝ), DA (t,s)) = -A (t,0) := by
    let a := fun s => A (t,s)
    have ha : ContDiff ℝ 1 a := hA.comp (contDiff_const.prodMk contDiff_id)
    have haS : HasCompactSupport a := WP.V5.Stage1.FermiCollar.hasCompactSupport_cylinder_angular_slice hAS t
    have hd (s : ℝ) : HasDerivAt a (DA (t,s)) s :=
      (hA.differentiable one_ne_zero (t,s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
    simp_rw [← (hd _).deriv]
    exact haS.integral_Ioi_deriv_eq ha 0
  have hRadial (s : ℝ) : (∫ t : ℝ, DB (t,s)) = 0 := by
    let b := fun t => B (t,s)
    have hb : ContDiff ℝ 1 b := hB.comp (contDiff_id.prodMk contDiff_const)
    have hbS : HasCompactSupport b := hasCompactSupport_horizontal_slice hBS s
    have hd (t : ℝ) : HasDerivAt b (DB (t,s)) t := by
      simpa only [b,DB,Function.comp_def,id_eq,one_mul] using (hB.differentiable one_ne_zero (t,s)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    have hDer : Integrable (deriv b) := hb.continuous_deriv_one.integrable_of_hasCompactSupport hbS.deriv
    have hI : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbS
    have hDerEq : DB ∘ (fun t : ℝ => (t,s)) = deriv b := funext fun t => ((hd t).deriv).symm
    change (∫ t : ℝ, (DB ∘ (fun t : ℝ => (t,s))) t) = 0
    rw [hDerEq]
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun t => (hb.differentiable one_ne_zero t).hasDerivAt) hDer hI
  have hFA : (∫ p in H, DA p) = -(∫ t : ℝ, A (t,0)) := by
    have hI : Integrable DA (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := hMeasure ▸ hIA
    rw [hMeasure,integral_prod DA hI]
    simp_rw [hAngular,integral_neg]
  have hFB : (∫ p in H, DB p) = 0 := by
    have hI : Integrable DB (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := hMeasure ▸ hIB
    rw [hMeasure,integral_prod_symm DB hI]
    simp only [hRadial,integral_zero]
  change (∫ p in H, DB p - DA p) = _
  rw [integral_sub hIB hIA,hFB,hFA,zero_sub,neg_neg]

end WP.Spectral.RelativeGeodesic
