import Papers.WP.Proof.Geometry.PlanarFirstMoment.Finiteness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.SinglePlanar
open Set MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
/-- The exact physical first moment of the original UNORIENTED planar
separating curves, with all original cusp labels and ALL physical cutoffs.
The possible g=2,n=0 exception is discharged by zero cusp overflow. -/
theorem single_planar_mean (hg : 2≤g) (k : ℕ) (hk : 2≤k) (L : ℝ) :
    (∫X : G.Moduli g n (fun _ => 0),(H.planarCount X k L : ℝ) ∂wpProbability G g n)=
      generalPlanarStarWindowCut P g n 1 (fun _ => k) (fun _ => Icc 0 L) := by
  by_cases hkn : k≤n
  · have hgn : (g,n)≠(2,0) := by intro h;have h' := congrArg Prod.snd h;simp only at h';omega
    have he : (fun X : G.Moduli g n (fun _ => 0) => (H.planarCount X k L : ℝ))=
        fun X => (generalPlanarStarWindowSum T g n 1 (fun _ => k)
          (pantsWindowTest (fun _ => Icc 0 L)) X).toReal := by
      funext X
      rw [←single_planar_count_eq_star T (by omega)]
      exact (ENNReal.toReal_natCast _).symm
    rw [he,integral_toReal
      (generalPlanarStarWindowSum_measurable H T MI _ _ (fun _ => measurableSet_Icc)).aemeasurable
      (Filter.Eventually.of_forall (fun X => by
        rw [←single_planar_count_eq_star T (by omega) X k L]
        exact ENNReal.natCast_lt_top _))]
    exact generalPlanarStar_windows_moment_toReal G H T MI _ hg (fun _ => hk) hgn
      _ (fun _ => measurableSet_Icc) (fun _ _ hx => hx.1)
  · have hz : ∀X : G.Moduli g n (fun _ => 0),H.planarCount X k L=0 :=
      fun X => single_planar_count_zero H X k L (Or.inr (by omega))
    simp only [hz,Nat.cast_zero,integral_zero]
    simp [generalPlanarStarWindowCut,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n<k)]

include T MI in
/-- Complete all-allocation version: the unstable k=0,1 terms vanish
literally, rather than being assigned unstable boundary volumes. -/
theorem single_planar_mean_all_allocations (hg : 2≤g) (k : ℕ) (L : ℝ) :
    (∫X : G.Moduli g n (fun _ => 0),(H.planarCount X k L : ℝ) ∂wpProbability G g n)=
      if 2≤k then generalPlanarStarWindowCut P g n 1 (fun _ => k) (fun _ => Icc 0 L) else 0 := by
  by_cases hk : 2≤k
  · rw [ite_eq_left hk]
    exact single_planar_mean G H T MI hg k hk L
  · rw [ite_eq_right hk]
    have hz : ∀X : G.Moduli g n (fun _ => 0),H.planarCount X k L=0 :=
      fun X => single_planar_count_zero H X k L (Or.inl (by omega))
    simp only [hz,Nat.cast_zero,integral_zero]

end WP.V5.Stage1.SinglePlanar
