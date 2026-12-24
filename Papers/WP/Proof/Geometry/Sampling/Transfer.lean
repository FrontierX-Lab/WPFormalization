import Papers.WP.Proof.Geometry.Sampling.Features

/-! Transfer finitely many mass observations at a given marked sample. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

open WP.Probability

theorem match_features {Xn : ℕ → PolishPointedProbability} {X : PolishPointedProbability}
    (h : SampleWeak Xn X) {k : ℕ} {I : Type} [Finite I] (F : Tests k I)
    (p : Fin k → X) (hp : ∀ i, p i ∈ X.measure.support)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ q : Fin k → Xn n,
      ∀ i, |feature (F.val i) (Xn n) q - feature (F.val i) X p| < r := by
  classical
  let _ := Fintype.ofFinite I
  let U := ball (F.profile X p) r
  have ho : IsOpen U := isOpen_ball
  have hpos : 0 < (F.law X : Measure (CompactCube I)) U := by
    change 0 < ((sample X.measure k).map (F.profile X)) U
    rw [Measure.map_apply (F.continuous_profile X).measurable ho.measurableSet]
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
      ((F.continuous_profile X).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
    have ha : univ.pi (fun i => ball (p i) δ) ⊆ F.profile X ⁻¹' U := by
      intro u hu
      exact hs ((dist_pi_lt_iff hδ).mpr (fun i => hu i (mem_univ _)))
    refine lt_of_lt_of_le ?_ (measure_mono ha)
    unfold sample
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      ((Measure.mem_support_iff_forall _).mp (hp i) _ (ball_mem_nhds _ hδ)).ne')
  have hx := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (F.law_tendsto h) ho
  filter_upwards [eventually_lt_of_lt_liminf (hpos.trans_le hx)] with n hn
  change 0 < ((sample (Xn n).measure k).map (F.profile (Xn n))) U at hn
  rw [Measure.map_apply (F.continuous_profile _).measurable ho.measurableSet] at hn
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero hn.ne'
  refine ⟨q, fun i => ?_⟩
  have hi := (dist_pi_lt_iff hr).mp (show dist (F.profile (Xn n) q)
    (F.profile X p) < r from hq) i
  change dist (feature (F.val i) (Xn n) q) (feature (F.val i) X p) < r at hi
  rwa [Real.dist_eq] at hi

end WP.V5.MeasuredGeometry.Sampling
