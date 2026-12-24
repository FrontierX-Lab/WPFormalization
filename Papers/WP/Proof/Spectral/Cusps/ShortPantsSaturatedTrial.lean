import Papers.WP.Proof.Spectral.Cusps.ShortPantsLipschitzEnergy
import Papers.WP.Proof.Geometry.ActualWeakGradient.SeparatedTrialEnergy

/-! The two genuine saturated signs are locally constant off the closed
waist tube. This confines the already proved weak-energy bound. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set Metric MeasureTheory Filter Function
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.CuspOpening

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A true signed trial that takes its two saturated values off its actual
closed waist tube has a locally constant original upper-plane lift there. -/
theorem actual_saturated_cutoff_weakEnergy_le {f : OrbitSurface Γ → ℝ}
    (hf : LipschitzWith 1 f) (U : Set (OrbitSurface Γ)) (hU : IsClosed U)
    (hOutside : ∀ x ∉ U, |f x| = 1) :
    weakEnergy Γ (fun q => (f q : ℂ)) ≤ 18 * OrbitSurface.area Γ U := by
  apply actual_one_lipschitz_cutoff_weakEnergy_le Γ hf U hU.measurableSet
  intro z hz
  let p : Plane := (z.re, z.im)
  let q : Plane → OrbitSurface Γ := actualPlaneProjection Γ
  have hUp : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hp : p ∈ upperPlane := z.im_pos
  have hN : upperPlane ∈ 𝓝 p := hUp.mem_nhds hp
  have hq : q p = OrbitSurface.projection Γ z := actualPlaneProjection_upstairs Γ z
  have hqc : ContinuousAt q p := (continuousOn_actualPlaneProjection Γ p hp).continuousAt hN
  have hO : ∀ᶠ x in 𝓝 p, q x ∉ U := by
    have hN' : Uᶜ ∈ 𝓝 (q p) := hU.isOpen_compl.mem_nhds (by rwa [hq])
    exact hqc.preimage_mem_nhds hN'
  have hClose : ∀ᶠ x in 𝓝 p, dist (f (q x)) (f (q p)) < 1 :=
    (hf.continuous.continuousAt.comp hqc).eventually (ball_mem_nhds _ zero_lt_one)
  have hLift (x : Plane) (hx : x ∈ upperPlane) : originalRealLift Γ f x = f (q x) := by
    let w : ℍ := ⟨⟨x.1, x.2⟩,hx⟩
    change originalRealLift Γ f (w.re,w.im) = f (q (w.re,w.im))
    rw [old_opening_plane_lift_projection,
      show q (w.re,w.im) = _ from actualPlaneProjection_upstairs Γ w]
  filter_upwards [hN,hO,hClose] with x hx hxO hxClose
  rw [hLift x hx, ← hq]
  have h1 : |f (q p)| = 1 := hOutside _ (hq ▸ hz)
  have h2 := hOutside (q x) hxO
  have heq : |f (q x)| = |f (q p)| := h2.trans h1.symm
  rcases abs_eq_abs.mp heq with h | h
  · exact h
  · rw [h, Real.dist_eq, show -f (q p) - f (q p) = -(2 * f (q p)) by ring,
      abs_neg, abs_mul, h1] at hxClose
    norm_num at hxClose

end WP.V5.Spectral.ShortPantsResidual
