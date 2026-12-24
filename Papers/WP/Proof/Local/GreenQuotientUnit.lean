import Papers.WP.Proof.Local.GreenSourceChart
import Papers.WP.Proof.Local.GreenUnitPatch
import Batteries.Tactic.OpenPrivate

/-! From the original metric normalization to the unit distributional
source on a hyperbolic quotient. -/
noncomputable section
set_option autoImplicit false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

open private original_complex_hyperbolic_dist_bounds
  local_log_remainder_of_comparable_distances from
  Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DiscGreenField

theorem green_lift_log_bound (a : ℍ) (u : OrbitSurface Γ → ℝ)
    (hn : ∃ C, ∀ᶠ q in 𝓝[≠] (π₀ a), |u q - actualGreenLogPole Γ (π₀ a) q| ≤ C) :
    ∃ C, ∀ᶠ z in 𝓝[≠] (a : ℂ),
      |realComplexLift Γ u z - (-(2 * Real.pi)⁻¹ * Real.log ‖z - (a : ℂ)‖)| ≤ C := by
  obtain ⟨C,hC⟩ := hn
  obtain ⟨A,B,hA,hB,hd⟩ := original_complex_hyperbolic_dist_bounds a
  obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ a
  let M := (2 * Real.pi)⁻¹ * (|Real.log (2 * A / 2)| + |Real.log (2 * B)|)
  refine ⟨C + M, ?_⟩
  rw [eventually_nhdsWithin_iff, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq a,
    eventually_map]
  have hh := (OrbitSurface.continuous_projection Γ).continuousAt (x := a) |>.eventually
    (eventually_nhdsWithin_iff.mp hC)
  filter_upwards [hd, ball_mem_nhds a hr, hh] with w hw hw' h
  intro hne
  have hne' : π₀ w ≠ π₀ a := by
    intro he
    have hs := hI.injective (a₁ := ⟨w,hw'⟩) (a₂ := ⟨a,mem_ball_self hr⟩) he
    exact hne (congrArg (fun x : ball a r => (x.val : ℂ)) hs)
  have heq : dist (π₀ w) (π₀ a) = dist w a :=
    hI.dist_eq ⟨w,hw'⟩ ⟨a,mem_ball_self hr⟩
  have hlog : |-(2*Real.pi)⁻¹ * Real.log ‖(w : ℂ) - (a : ℂ)‖ -
      actualGreenLogPole Γ (π₀ a) (π₀ w)| ≤ M := by
    rw [dist_eq_norm] at hw
    have hl := local_log_remainder_of_comparable_distances (2 * A) B
      (dist (π₀ w) (π₀ a)) (2 * ‖(w : ℂ) - (a : ℂ)‖)
      (by positivity) hB (dist_pos.mpr hne') (mul_pos (by norm_num)
        (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      (by rw [heq]; linarith [hw.1])
      (by rw [heq]; linarith [hw.2, dist_nonneg (x := w) (y := a)])
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hl
    exact hl
  rw [realComplexLift_projection]
  exact (abs_sub_le _ (actualGreenLogPole Γ (π₀ a) (π₀ w)) _).trans
    (add_le_add (h hne') ((abs_sub_comm _ _).le.trans hlog))

/-- No additional Dirichlet or capacity hypothesis is needed for a harmonic
pole with the specified bounded remainder on the original quotient. -/
theorem green_unit_source_of_log_bound (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, π₀ z ∈ U \ {o} → HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hn : ∃ C, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ C) :
    HasGreenUnitSource Γ U o u hu := by
  apply hasGreenUnitSource_of_local Γ U hU o ho u hu
  intro q hq
  obtain ⟨a,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ a
  let B := ball a r ∩ π₀ ⁻¹' U
  have hb : IsOpen B := isOpen_ball.inter (hU.preimage (OrbitSurface.continuous_projection Γ))
  have ha : a ∈ B := ⟨mem_ball_self hr, hq⟩
  have hi : InjOn π₀ B := fun z hz y hy h => congrArg Subtype.val
    (hI.injective (a₁ := ⟨z,hz.1⟩) (a₂ := ⟨y,hy.1⟩) h)
  have hsub : π₀ '' B ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact hz.2
  refine ⟨π₀ '' B, (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.image_mem_nhds
    (hb.mem_nhds ha), hsub, ?_⟩
  intro v hc hs hp hv
  obtain ⟨w,hw,hwc,hws,he⟩ := green_chart_test Γ hb hi v hc hs hv
  rw [green_pair_chart Γ hb hi U hsub o u v _ _ hs hp w hws he]
  by_cases h : o ∈ π₀ '' B
  · obtain ⟨p,hpB,rfl⟩ := h
    have hh (z : ℂ) (hz : z ∈ UpperHalfPlane.coe '' B) (hne : z ≠ (p : ℂ)) :
        HarmonicAt (realComplexLift Γ u) z := by
      obtain ⟨t,ht,rfl⟩ := hz
      exact hu t ⟨ht.2, fun e => hne (congrArg UpperHalfPlane.coe (hi ht hpB e))⟩
    have hh' : ∀ᶠ z in 𝓝[≠] (p : ℂ), HarmonicAt (realComplexLift Γ u) z := by
      have hD := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hb
      filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds
        (show (p : ℂ) ∈ UpperHalfPlane.coe '' B from ⟨p,hpB,rfl⟩)),
          self_mem_nhdsWithin] with z hz hne
      exact hh z hz hne
    have heq : w (p : ℂ) = v (π₀ p) :=
      (he p hpB).eq_of_nhds.trans (realComplexLift_projection Γ v p)
    have hpw : w =ᶠ[𝓝 (p : ℂ)] fun _ => w (p : ℂ) := by
      rw [heq]
      exact (he p hpB).trans (green_lift_constant Γ hp)
    exact (euclideanPair_pole _ w (p : ℂ) (fun z hz => hh z (hws hz)) hh'
      (green_lift_log_bound Γ p u hn) hw hwc hpw).trans heq
  · have hh (z : ℂ) (hz : z ∈ tsupport w) : HarmonicAt (realComplexLift Γ u) z := by
      obtain ⟨t,ht,rfl⟩ := hws hz
      exact hu t ⟨ht.2, fun e => h ⟨t,ht,e⟩⟩
    rw [euclideanPair_harmonic _ w hh hw hwc]
    exact (image_eq_zero_of_notMem_tsupport (fun ho' => h (hs ho'))).symm

end WP.V5.Local.ConformalWitness.AnchoredHull
