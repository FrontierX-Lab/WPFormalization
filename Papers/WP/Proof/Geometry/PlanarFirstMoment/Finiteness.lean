import Papers.WP.Proof.Geometry.PlanarFirstMoment.Range
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.SinglePlanar
open Set MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n r : ℕ}

include G in
/-- True finite orthant integral, proved from the literal finite WP
polynomial on bounded windows, with its original physical Jacobian. -/
theorem actual_star_orthant_ne_top (k : Fin r → ℕ) (hg : 2≤g) (hk : ∀i,2≤k i)
    (I : Fin r → Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (L : ℝ) (hsub : ∀i,I i⊆Icc 0 L) :
    generalPlanarStarOrthantIntegral P g n r k (pantsWindowTest I)≠⊤ := by
  have hi := generalPlanarStarWindowIntegral_integrable P g n r k I L hsub
  have hn : 0≤ᵐ[volume.restrict {x : Fin r → ℝ | ∀i,x i∈I i}]
      (fun x => generalPlanarStarVolumeIntegrand P g n r k x*∏i,x i) := by
    filter_upwards [ae_restrict_mem (pants_window_set_measurable I hI)] with x hx
    have hx0 : ∀i,0≤x i := fun i => (hsub i (hx i)).1
    exact mul_nonneg (generalPlanarStarVolumeIntegrand_nonneg G k hg hk x hx0)
      (Finset.prod_nonneg (fun i _ => hx0 i))
  have hfin := (hasFiniteIntegral_iff_ofReal hn).mp hi.2
  rw [generalPlanarStar_window_orthant_lintegral g n r k I hI
    (fun i x hx => (hsub i hx).1)]
  apply ne_top_of_le_ne_top (ne_of_lt hfin)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (pants_window_set_measurable I hI)] with x hx
  have hx0 : ∀i,0≤x i := fun i => (hsub i (hx i)).1
  rw [mul_comm (generalPlanarStarVolumeIntegrand P g n r k x),
    ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => hx0 i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hx0 i),mul_comm]

include T MI in
/-- The actual probability first moment is finite for every physical
cutoff, including unstable and overflow cusp allocations. -/
theorem single_planar_lintegral_ne_top (hg : 2≤g) (k : ℕ) (L : ℝ) :
    (∫⁻X : G.Moduli g n (fun _ => 0),(H.planarCount X k L : ℝ≥0∞)
      ∂wpProbability G g n)≠⊤ := by
  by_cases hk : 2≤k ∧ k≤n
  · have he : (fun X : G.Moduli g n (fun _ => 0) => (H.planarCount X k L : ℝ≥0∞))=
        generalPlanarStarWindowSum T g n 1 (fun _ => k) (pantsWindowTest (fun _ => Icc 0 L)) := by
      funext X
      exact single_planar_count_eq_star T (by omega) X k L
    rw [he,generalPlanarStar_probability_lintegral T MI (by omega) (fun _ => hk.1)
      (by intro h;have h' := congrArg Prod.snd h;simp only at h';omega)
      _ (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))]
    have hmass : G.wpMeasure g n (fun _ => 0) univ≠0 := by
      intro hz
      have hp := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n
        (by unfold Stable;omega) (by omega)
      simp only [cuspVolume,wpVolume,hz,ENNReal.toReal_zero] at hp
      exact (lt_irrefl 0) hp
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmass) (by simp)
    · exact actual_star_orthant_ne_top G _ (by omega) (fun _ => hk.1)
        _ (fun _ => measurableSet_Icc) (max 0 L)
        (fun _ x hx => ⟨hx.1,hx.2.trans (le_max_right _ _)⟩)
  · have hz : ∀X : G.Moduli g n (fun _ => 0),H.planarCount X k L=0 :=
      fun X => single_planar_count_zero H X k L (by omega)
    simp [hz]

include T MI in
/-- Real integrability is derived from actual MI and finite polynomial
integrals, not from the false long-length collar cardinal bound. -/
theorem single_planar_integrable (hg : 2≤g) (k : ℕ) (L : ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => (H.planarCount X k L : ℝ))
      (wpProbability G g n) := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) => (H.planarCount X k L : ℝ≥0∞)) := by
    have he : (fun X : G.Moduli g n (fun _ => 0) => (H.planarCount X k L : ℝ≥0∞))=
        generalPlanarStarWindowSum T g n 1 (fun _ => k) (pantsWindowTest (fun _ => Icc 0 L)) := by
      funext X
      exact single_planar_count_eq_star T (by omega) X k L
    rw [he]
    exact generalPlanarStarWindowSum_measurable H T MI _ _ (fun _ => measurableSet_Icc)
  simpa only [ENNReal.toReal_natCast] using
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (single_planar_lintegral_ne_top G T MI hg k L)

end WP.V5.Stage1.SinglePlanar
