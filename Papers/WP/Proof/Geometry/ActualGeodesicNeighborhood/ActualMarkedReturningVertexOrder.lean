import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ParametrizedAngularRotation
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.MarkedGeodesicLiftUniqueness
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.FramedAxisRaySide
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinOppositeGeodesicRays
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.OppositeRayCyclicOrder

/-! The actual signed returning arm determines the cyclic order at its
original labelled vertex, using the same local lifted rays chosen by the
ribbon construction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

/-- At a true retained returning vertex, the forward cuff ray, the
positive-shore return, and the backward cuff ray have the exact
cyclic order of the actual Klein star. -/
theorem actual_marked_returning_vertex_angular_order
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (p : OrbitSurface Γ)
    (θ : DartAt N p → ℝ) (hθ : ParametrizedVertexAngles N p θ)
    (d : Fin 3 ≃ DartAt N p)
    (P : SL(2, ℝ)) (s : ℝ) (a : ℝ → ℍ) (ha : Isometry a)
    (ha₀ : a 0 = conjugateAxis P s)
    (hF : ∀ t, OrbitSurface.projection Γ (conjugateAxis P (s + t)) =
      N.curve (d 0).val.1 (dartTravel N (d 0).val t))
    (hA : ∀ t, OrbitSurface.projection Γ (a t) =
      N.curve (d 1).val.1 (dartTravel N (d 1).val t))
    (hB : ∀ t, OrbitSurface.projection Γ (conjugateAxis P (s - t)) =
      N.curve (d 2).val.1 (dartTravel N (d 2).val t))
    (hSide : ∀ t ∈ Ioo 0 (N.finish (d 1).val.1 - N.start (d 1).val.1),
      (P⁻¹ • a t).re < 0) :
    let α := θ ∘ d
    (α 0 < α 1 ∧ α 1 < α 2) ∨
    (α 1 < α 2 ∧ α 2 < α 0) ∨
    (α 2 < α 0 ∧ α 0 < α 1) := by
  obtain ⟨z,r,δ,b,hz,hr,hδ,_,hWidths,hChart,hRays,_,hRead⟩ := hθ
  have hz₀ : OrbitSurface.projection Γ (a 0) = p := by
    rw [hA,dartTravel]
    simpa only [dartStart,add_zero,sub_zero] using (d 1).property
  obtain ⟨κ,hκ⟩ := (OrbitSurface.projection_eq_iff Γ (a 0) z).mp (hz₀.trans hz.symm)
  let Q := (κ : SL(2, ℝ)) * P
  let w (t : ℝ) := (κ : SL(2, ℝ)) • a t
  have hw : Isometry w := (OrbitSurface.isometry_action Γ κ).comp ha
  have hQ : conjugateAxis Q s = z := by
    change ((κ : SL(2, ℝ)) * P) • axis s = z
    rw [mul_smul, ← show a 0 = P • axis s from ha₀]
    exact hκ
  let F (t : ℝ) := conjugateAxis Q (s + t)
  let B (t : ℝ) := conjugateAxis Q (s - t)
  have hIsoF : Isometry F := (isometry_conjugateAxis Q).comp (isometry_add_left s)
  have hSubtract : Isometry (fun t : ℝ => s - t) := by
    apply Isometry.of_dist_eq
    intro u v
    rw [Real.dist_eq,Real.dist_eq,show (s - u) - (s - v) = -(u - v) by ring,abs_neg]
  have hIsoB : Isometry B := (isometry_conjugateAxis Q).comp hSubtract
  have hBaseF : F 0 = z := by simpa only [F,add_zero] using hQ
  have hBasew : w 0 = z := hκ
  have hBaseB : B 0 = z := by simpa only [B,sub_zero] using hQ
  have hForward : b (d 0) = F := by
    apply actual_geodesic_rays_eq_of_same_projected_dart Γ z r hr hChart
      (b (d 0)) F (hRays (d 0)).1 hIsoF (hRays (d 0)).2.1 hBaseF
    intro t
    rw [(hRays (d 0)).2.2 t, ← hF]
    change _ = OrbitSurface.projection Γ (((κ : SL(2, ℝ)) * P) • axis (s + t))
    rw [mul_smul]
    exact (OrbitSurface.projection_smul Γ κ _).symm
  have hArm : b (d 1) = w := by
    apply actual_geodesic_rays_eq_of_same_projected_dart Γ z r hr hChart
      (b (d 1)) w (hRays (d 1)).1 hw (hRays (d 1)).2.1 hBasew
    intro t
    rw [(hRays (d 1)).2.2 t, ← hA]
    exact (OrbitSurface.projection_smul Γ κ _).symm
  have hBackward : b (d 2) = B := by
    apply actual_geodesic_rays_eq_of_same_projected_dart Γ z r hr hChart
      (b (d 2)) B (hRays (d 2)).1 hIsoB (hRays (d 2)).2.1 hBaseB
    intro t
    rw [(hRays (d 2)).2.2 t, ← hB]
    change _ = OrbitSurface.projection Γ (((κ : SL(2, ℝ)) * P) • axis (s - t))
    rw [mul_smul]
    exact (OrbitSurface.projection_smul Γ κ _).symm
  let x := klein (F δ) - klein z
  let y := klein (w δ) - klein z
  have hRoom := hWidths (d 1).val.1
  have hLen := sub_pos.mpr (N.interval_pos (d 1).val.1)
  have hSide' : (Q⁻¹ • w δ).re < 0 := by
    have h := hSide δ ⟨hδ,hRoom.trans_lt (half_lt_self hLen)⟩
    change ((((κ : SL(2, ℝ)) * P)⁻¹) • ((κ : SL(2, ℝ)) • a δ)).re < 0
    rwa [mul_inv_rev,mul_smul,inv_smul_smul]
  have hCross : 0 < x.re * y.im - x.im * y.re := by
    change 0 < orient (klein z) (klein (F δ)) (klein (w δ))
    rw [← hQ]
    exact (actual_framed_axis_orientation_sign Q s (s + δ) (lt_add_of_pos_right s hδ) (w δ)).1.mpr
      hSide'
  obtain ⟨ρ,hρ,hOpp⟩ := actual_klein_opposite_geodesic_rays (conjugateAxis Q)
    (isometry_conjugateAxis Q) (s - δ) s (s + δ) (sub_lt_self s hδ)
    (lt_add_of_pos_right s hδ)
  have h₀ : θ (d 0) = x.arg := by rw [hRead,hForward]
  have h₁ : θ (d 1) = y.arg := by rw [hRead,hArm]
  have h₂ : θ (d 2) = (-x).arg := by
    rw [hRead,hBackward]
    have hEq : klein (B δ) - klein z = ρ • (-x) := by
      simpa only [B,x,F,hQ] using hOpp
    rw [hEq,Complex.real_smul,Complex.arg_real_mul _ hρ]
  simpa only [Function.comp_apply,h₀,h₁,h₂] using
    complex_opposite_rays_positive_cross_cyclic_order x y hCross

end WP.V5.Stage1.GeodesicNeighborhood
