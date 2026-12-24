import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalAreaBallReadout

/-! Read the original volume-profile and log-exponent conclusion on the
literal infinite plane code. Its positive local mass and measurable radial
coordinates are part of the geometry of that code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Metric MeasureTheory Set Filter WP.V5.MeasuredGeometry
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian
open TangentCoding WP.Geometry.HyperbolicModel

/-- The radial absolute continuity in Le Gall's Proposition 1 implies
the simultaneous zero-sphere property on the exact coded volume. -/
theorem labelledPlane_null_sphere_of_radial_absCont (w : ProperPlanePaths)
    (hAC : let Y := labelledPlane w
      (Y.measure.map (fun x : Y => dist x Y.root)) ≪ (volume : Measure ℝ))
    (r : ℝ) : (labelledPlane w).measure (sphere (labelledPlane w).root r) = 0 := by
  let Y := labelledPlane w
  let f (x : Y) := dist x Y.root
  have hAC' : Y.measure.map f ≪ (volume : Measure ℝ) := hAC
  have hf : Measurable f := (continuous_id.dist continuous_const).measurable
  have hm : (Y.measure.map f) {r} = 0 := hAC' (by simp)
  rw [Measure.map_apply hf (measurableSet_singleton _)] at hm
  exact hm

/-- The actual plane path law in Corollary 21.2 needs neither an independent
measurability premise for its radial observables nor a separate positivity
input. The full-area source coupling and the radial absolute-continuity
statement on these same codes remain explicit. -/
theorem actual_brownian_plane_profile_of_localGP_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Γ : ℕ → Ω → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    (o : (n : ℕ) → (ω : Ω) → OrbitSurface (Γ n ω))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (plane : Ω → NonnegativeProperPlanePaths) (hPlane : Measurable plane)
    (hAC : ∀ ω, let Y := labelledPlane (plane ω).val
      (Y.measure.map (fun x : Y => dist x Y.root)) ≪ (volume : Measure ℝ))
    (hMass : ∀ (n : ℕ) (r : ℝ≥0), Measurable (fun ω : Ω =>
      (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n*r))).toReal))
    (hCoupling : ∀ᵐ ω ∂P, Tendsto (fun n =>
      localGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n))
        (labelledPlane (plane ω).val)) atTop (𝓝 0)) :
    let Y : Ω → ProperPointedMeasured := fun ω => labelledPlane (plane ω).val
    let hNull := fun ω => labelledPlane_null_sphere_of_radial_absCont (plane ω).val (hAC ω)
    WP.Probability.LawConverges (fun _ : ℕ => P)
      (fun n ω => OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP)
      P (fun ω => properLimitAreaProfile (Y ω) (hNull ω)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P {ω | ε ≤ |Real.log ((OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal) /
        Real.log (L n)-4|}) atTop (𝓝 0) := by
  intro Y hNull
  have hPos : ∀ᵐ ω ∂P, 0 < ((Y ω).measure (closedBall (Y ω).root 1)).toReal :=
    ae_of_all _ (fun ω => labelledPlane_closedBall_area_pos (plane ω).val zero_lt_one)
  have hLim (r : ℝ≥0) : Measurable (fun ω : Ω =>
      ((Y ω).measure (closedBall (Y ω).root (r : ℝ))).toReal) := by
    change Measurable (fun ω => (planeClosedBallArea (plane ω) (r : ℝ)).toReal)
    have hAt : Measurable (fun w => planeClosedBallArea w (r : ℝ)) :=
      Measurable.of_uncurry_right (f := planeClosedBallArea) measurable_planeClosedBallArea
    exact ENNReal.measurable_toReal.comp (hAt.comp hPlane)
  exact actual_radial_profile_and_exponent_of_localGP_coupling P Γ o L hL hScale Y hNull
    hPos hMass hLim hCoupling

open WP.V5.Local WP.V5.Local.Representation

/-- Corollary 21.2 on the literal coherent rooted quotient and coded
Brownian-plane law. Measurability follows from the original group, physical
root and paths. The (21.4) coupling and the source radial absolute
continuity are the remaining mathematical inputs. -/
theorem actual_brownian_plane_profile_of_native_rooted_coupling {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → Ω → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (z : ℕ → Ω → ℍ) (hz : ∀ n, Measurable (z n))
    (l : (n : ℕ) → (ω : Ω) → SL2Lift (Deck (G n ω)))
    [∀ n ω, DiscreteTopology (l n ω).group] [∀ n ω, IsCancelSMul (l n ω).group ℍ]
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (plane : Ω → NonnegativeProperPlanePaths) (hPlane : Measurable plane)
    (hAC : ∀ ω, let Y := labelledPlane (plane ω).val
      (Y.measure.map (fun x : Y => dist x Y.root)) ≪ (volume : Measure ℝ)) :
    let Γ (n : ℕ) (ω : Ω) := (l n ω).group
    let o (n : ℕ) (ω : Ω) := WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ n ω) (z n ω)
    let Y (ω : Ω) := labelledPlane (plane ω).val
    let hNull := fun ω => labelledPlane_null_sphere_of_radial_absCont (plane ω).val (hAC ω)
    (∀ᵐ ω ∂P, Tendsto (fun n => localGP (scaledFullAreaProper (Γ n ω) (o n ω)
      (L n) (hL n)) (Y ω)) atTop (𝓝 0)) →
    WP.Probability.LawConverges (fun _ : ℕ => P)
      (fun n ω => WP.Geometry.HyperbolicModel.OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP)
      P (fun ω => properLimitAreaProfile (Y ω) (hNull ω)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P {ω | ε ≤ |Real.log ((WP.Geometry.HyperbolicModel.OrbitSurface.area (Γ n ω)
        (closedBall (o n ω) (L n))).toReal) / Real.log (L n)-4|}) atTop (𝓝 0) := by
  intro Γ o Y hNull hCoupling
  have hMass (n : ℕ) (r : ℝ≥0) :
      Measurable (fun ω => (WP.Geometry.HyperbolicModel.OrbitSurface.area (Γ n ω)
        (closedBall (o n ω) (L n*r))).toReal) := by
    simp_rw [o, Γ, lifted_rootedClosedBallArea_eq (G _ _) (l _ _)]
    exact ENNReal.measurable_toReal.comp (measurable_rootedClosedBallArea
      (hG n) (hz n) measurable_const)
  exact actual_brownian_plane_profile_of_localGP_coupling P Γ o L hL hScale
    plane hPlane hAC hMass hCoupling

end WP.V5.Brownian
