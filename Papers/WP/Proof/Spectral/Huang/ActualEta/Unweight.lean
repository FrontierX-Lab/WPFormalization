import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Continuation
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.FunnelTarget

/-! Coordinate unweighting on the ORIGINAL open set (1,infinity). No
local finiteness is imposed at the excluded point1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualEta
open MeasureTheory Set Complex Filter TopologicalSpace CriticalCountProof CriticalMeanProof CriticalMeanSource
open WP.V5.Task2.CriticalMoving ModelDistribution
open scoped _root_.Topology Distributions

lemma real_test_div_coordinate (phi : RealTest) (q : ℝ) (hq : 0 < q)
    (hphi : tsupport phi ⊆ Ioi q) :
    ∃ xi : RealTest, (tsupport xi ⊆ Ioi q) ∧ (∀ x : ℝ, x*xi x=phi x) := by
  let f : ℝ → ℝ := fun x => phi x/x
  have hn : (0 : ℝ) ∉ tsupport phi := by
    intro h
    have hh := hphi h
    exact not_lt_of_ge hq.le hh
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x=0
    · subst x
      have hz : (phi : ℝ → ℝ) =ᶠ[𝓝 0] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
      have he : f =ᶠ[𝓝 0] (fun _ : ℝ => 0) := by
        filter_upwards [hz] with y hy
        change phi y/y=0
        rw [hy,zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact phi.contDiff.contDiffAt.div contDiff_id.contDiffAt hx
  have hc : HasCompactSupport f := by
    change HasCompactSupport (fun x : ℝ => phi x*x⁻¹)
    exact phi.hasCompactSupport.mul_right
  let xi : RealTest := ⟨f,hf,hc,subset_univ _⟩
  have hs : tsupport xi ⊆ tsupport phi := by
    change tsupport (fun x : ℝ => phi x*(x)⁻¹) ⊆ tsupport phi
    exact tsupport_mul_subset_left
  refine ⟨xi,hs.trans hphi,?_⟩
  intro x
  change x*(phi x/x)=phi x
  by_cases hx : x=0
  · subst x
    rw [image_eq_zero_of_notMem_tsupport hn]
    simp
  · field_simp

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open NativeFullAssembly WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next
universe u v w

/-- The actual characterized exceptional measure, unweighted by the
coordinate x, equals the original physical model on every smooth test above
q>1, for an internally chosen cutoff containing ALL relevant model mass. -/
theorem actual_unweighted_test_finite_model {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource W A.bordered) (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ModelZeta.ActualZetaContinuation Z)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b) (q : ℝ) (hq : 1 < q) :
    ∃ S : ℝ, 0 < S ∧ (∀ s : ℝ, S ≤ s → modelPoint b s < q) ∧
      ∀ phi : RealTest, tsupport phi ⊆ Ioi q →
        (∫ x : ℝ, phi x ∂V.measureOnReal) =
          ∫ s : ℝ in Ioc 0 S, FunnelLaplace.waistWeight s*phi (modelPoint b s) := by
  obtain ⟨T,S,hT,hS,htail,hEq⟩ := source_actual_weighted_distribution_above_one
    G H A Bsrc W Dsrc F BG J PC Z hZ b V.extension q hq
  refine ⟨S,hS,htail,?_⟩
  intro phi hphi
  obtain ⟨xi,hxiS,hxi⟩ := real_test_div_coordinate phi q (by linarith) hphi
  have hex : ExceptionalTest xi := ⟨xi.contDiff,xi.hasCompactSupport,
    fun x hx => hq.trans (hxiS hx)⟩
  have hV := (V.weighted xi hex).2
  have hTx : T xi=((∫ x : ℝ, phi x ∂V.measureOnReal : ℝ) : ℂ) := by
    rw [hT,hV,V.integral_measureOnReal _ phi.continuous]
    congr 1
    exact integral_congr_ae (ae_of_all _ (fun x => hxi x.val))
  have hMx : finiteModelDistribution b S xi =
      ((∫ s : ℝ in Ioc 0 S, FunnelLaplace.waistWeight s*phi (modelPoint b s) : ℝ) : ℂ) := by
    rw [finite_model_distribution_physical,← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _hs
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    have hx := congrArg Complex.ofReal (hxi (modelPoint b s))
    rw [Complex.ofReal_mul] at hx
    rw [mul_assoc,hx]
  exact Complex.ofReal_injective (hTx.symm.trans ((hEq xi hxiS).trans hMx))

end WP.V5.Spectral.ActualEta
