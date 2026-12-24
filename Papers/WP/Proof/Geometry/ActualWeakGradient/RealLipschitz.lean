import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Mathlib.Analysis.Calculus.Rademacher

/-! The shared real Lipschitz weak-gradient lemmas for the cusp cutoff
and cusp-opening proofs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets

private theorem globally_lipschitz_of_compact_smooth (φ : Plane → ℝ)
    (hd : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ D : NNReal, LipschitzWith D φ := by
  obtain ⟨b,hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  let D : NNReal := ⟨max b 0,le_max_right _ _⟩
  refine ⟨D,lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp)) ?_⟩
  intro p
  exact (hb p).trans (le_max_left _ _)

private theorem locallyIntegrableOn_ofReal {U : Set Plane} {f : Plane → ℝ}
    (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun p => (f p : ℂ)) U volume := by
  intro p hp
  obtain ⟨S,hS,hI⟩ := hf p hp
  exact ⟨S,hS,hI.ofReal⟩

/-- Genuine weak derivatives of a real Lipschitz function on an open
coordinate patch, via the finite-dimensional Lipschitz extension and
Mathlib's integration-by-parts formula. -/
theorem weakGradientOn_real_lipschitz {U : Set Plane} (hU : IsOpen U)
    {f : Plane → ℝ} {D : NNReal} (hf : LipschitzOnWith D f U) :
    WeakGradientOn U (fun p => (f p : ℂ))
      (fun p => ((lineDeriv ℝ f p (1,0) : ℝ) : ℂ)) (fun p => ((lineDeriv ℝ f p (0,1) : ℝ) : ℂ)) := by
  obtain ⟨F,hF,he⟩ := hf.extend_finite_dimension
  have heD (p : Plane) (hp : p ∈ U) (v : Plane) :
      lineDeriv ℝ f p v = lineDeriv ℝ F p v :=
    Filter.EventuallyEq.lineDeriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) he)
  have hloc (v : Plane) : LocallyIntegrableOn (fun p => lineDeriv ℝ f p v) U volume := by
    have hLoc := (locallyIntegrableOn_univ.mpr (hF.locallyIntegrable_lineDeriv (μ:=volume) v)).mono_set
      (subset_univ U)
    exact hLoc.congr (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact (heD p hp v).symm)
  refine ⟨locallyIntegrableOn_ofReal (hf.continuousOn.locallyIntegrableOn hU.measurableSet),
    locallyIntegrableOn_ofReal (hloc (1,0)),locallyIntegrableOn_ofReal (hloc (0,1)),?_⟩
  intro φ hφ hc hs
  obtain ⟨K,hK⟩ := globally_lipschitz_of_compact_smooth φ hφ hc
  have htest (v : Plane) :
      (∫ p in U, (f p : ℂ) * (fderiv ℝ φ p v : ℂ)) =
        -(∫ p in U, ((lineDeriv ℝ f p v : ℝ) : ℂ) * (φ p : ℂ)) := by
    have hD : tsupport (fun p => fderiv ℝ φ p v) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ v).trans hs
    rw [actual_test_mul_integral_full U _ hD _,actual_test_mul_integral_full U φ hs _]
    have left : (∫ p, (f p : ℂ) * (fderiv ℝ φ p v : ℂ)) =
        ∫ p, (F p : ℂ) * (fderiv ℝ φ p v : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        dsimp only
        by_cases hp : p ∈ U
        · rw [he hp]
        · have hzero : fderiv ℝ φ p v = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q : Plane => fderiv ℝ φ q v)
              (fun hmem => hp (hD hmem))
          simp [hzero]
    have right : (∫ p, ((lineDeriv ℝ f p v : ℝ) : ℂ) * (φ p : ℂ)) =
        ∫ p, ((lineDeriv ℝ F p v : ℝ) : ℂ) * (φ p : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        dsimp only
        by_cases hp : p ∈ U
        · rw [heD p hp v]
        · have hzero : φ p = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hp (hs hmem))
          simp [hzero]
    rw [left,right]
    have hφD (p : Plane) :
        lineDeriv ℝ φ p (-v) = -(fderiv ℝ φ p v) := by
      rw [((hφ.differentiable (by simp)) p).lineDeriv_eq_fderiv,map_neg]
    have hi := hF.integral_lineDeriv_mul_eq (μ:=volume) hK hc v
    simp_rw [hφD,neg_mul,mul_comm (fderiv ℝ φ _ v),integral_neg] at hi
    have hR : (∫ p, F p * fderiv ℝ φ p v) = -(∫ p, lineDeriv ℝ F p v * φ p) :=
      neg_eq_iff_eq_neg.mp hi.symm
    simp_rw [←Complex.ofReal_mul,integral_complex_ofReal,hR,Complex.ofReal_neg]
  exact ⟨htest (1,0),htest (0,1)⟩

/-- If each compact set of tests fits in an open patch with the same weak
gradient, then the global weak formula follows with no change of test. -/
theorem weakGradientOn_of_compact_neighborhood {U : Set Plane} {f gx gy : Plane → ℂ}
    (hcompact : ∀ S : Set Plane, IsCompact S → S ⊆ U →
      ∃ V : Set Plane, IsOpen V ∧ S ⊆ V ∧ WeakGradientOn V f gx gy) :
    WeakGradientOn U f gx gy := by
  have hlocal (g : Plane → ℂ)
      (hg : ∀ V : Set Plane, WeakGradientOn V f gx gy →
          LocallyIntegrableOn g V volume) :
      LocallyIntegrableOn g U volume := by
    intro p hp
    obtain ⟨V,hV,hpV,hW⟩ := hcompact ({p} : Set Plane) isCompact_singleton (singleton_subset_iff.mpr hp)
    have h := hg V hW p (hpV (mem_singleton _))
    rw [hV.nhdsWithin_eq (hpV (mem_singleton _))] at h
    exact h.filter_mono nhdsWithin_le_nhds
  refine ⟨hlocal _ (fun _ h => h.1),hlocal _ (fun _ h => h.2.1),
    hlocal _ (fun _ h => h.2.2.1),?_⟩
  intro φ hφ hc hs
  obtain ⟨V,_hV,hSV,hW⟩ := hcompact (tsupport φ) hc.isCompact hs
  have ht := weakGradientOn_full_formula hW φ hφ hc hSV
  have hdS (v : Plane) : tsupport (fun p => fderiv ℝ φ p v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  rw [actual_test_mul_integral_full U (testX φ) (hdS (1,0)) _,
    actual_test_mul_integral_full U (testY φ) (hdS (0,1)) _,
    actual_test_mul_integral_full U φ hs _,actual_test_mul_integral_full U φ hs _]
  exact ht

end WP.V5.Stage1.FermiCollar
