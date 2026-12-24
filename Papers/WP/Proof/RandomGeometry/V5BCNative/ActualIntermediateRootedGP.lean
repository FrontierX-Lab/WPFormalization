import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualAreaTransport
import Papers.WP.Proof.Geometry.CompactBallRestriction.UntrimmedGP

/-! The unnormalized clipped intermediate surface in the proof of Theorem
21.1, with its original full-area scale, raw root, and actual compact carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- The compact intermediate trimming uses the literal area normalization
`1/(vWP * L^4)` on the actual clipping pushforward, keeping the raw root. -/
def scaledIntermediateTrimPointedMeasured
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (o : OrbitSurface Γ)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (L : ℝ) (hL : 0<L) : CompactPointedMeasured :=
  let Y := originalSphereScaledTrimPointedMeasured Γ o hArea L⁻¹ (inv_pos.mpr hL)
  { toPointedMeasured := { Y.toPointedMeasured with
      measure := (scaledFullAreaProper Γ o L hL).measure.map (originalSphereTrimProjection Γ o) }
    compact := Y.compact
    finite := by
      let μ := (scaledFullAreaProper Γ o L hL).measure
      let _ : IsFiniteMeasure μ := ⟨by
        change ((((vWP*L^4)⁻¹).toNNReal : ℝ≥0∞) * OrbitSurface.area Γ univ) < ⊤
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr hArea)⟩
      exact Measure.isFiniteMeasure_map _ _ }

/-- Formula (Y.15) for the same clipping projection used by the actual
compact carrier, followed by the rooted GP comparison of full and clipped
finite areas in the proof of the untrimmed limit. -/
theorem original_Y15_rooted_gp
    (R α : ℝ) (hR : 0<R) (hα : 0<α ∧ α<1)
    (Γ : ℕ → Subgroup SL(2,ℝ)) [∀ n, DiscreteTopology (Γ n)] [∀ n, IsCancelSMul (Γ n) ℍ]
    [∀ n, Fintype (ParabolicCuspClass (Γ n))]
    (o : (n : ℕ) → OrbitSurface (Γ n))
    (hFinite : ∀ n, OrbitSurface.area (Γ n) univ ≠ ⊤)
    (L : ℕ → ℝ) (hL : ∀ n, 0<L n) (hScale : Tendsto L atTop atTop)
    (hCusps : ∀ n, Fintype.card (ParabolicCuspClass (Γ n)) = intermediateSize R α (L n)+1) :
    let X (n : ℕ) := (scaledFullAreaProper (Γ n) (o n) (L n) (hL n)).toPointedMeasured
    let Y (n : ℕ) :=
      (scaledIntermediateTrimPointedMeasured (Γ n) (o n) (hFinite n) (L n) (hL n)).toPointedMeasured
    (∀ (n : ℕ) (ε : ℝ), 0<ε →
      (X n).measure {x : X n | ε < dist x (originalSphereUnitCuspProjection (Γ n) x)} =
        ENNReal.ofReal (badTransportMass R α ε (L n))) ∧
    Tendsto (fun n => compactGP (X n) (Y n)) atTop (𝓝 0) := by
  classical
  intro X Y
  have hMass (n : ℕ) (ε : ℝ) (hε : 0<ε) :
      (X n).measure {x : X n | ε < dist x (originalSphereUnitCuspProjection (Γ n) x)} =
        ENNReal.ofReal (badTransportMass R α ε (L n)) := by
    let T := originalSphereUnitCuspProjection (Γ n)
    let H := actual_complete_unit_cusp_framed_displacement_tail (Γ n)
    obtain ⟨_,_,_,_,_,_,_,hArea,_,_⟩ := (H.choose_spec.choose_spec).choose_spec
    have he : ({x : X n | ε < dist x (T x)} : Set (OrbitSurface (Γ n))) =
        {x | ε * L n < dist x (T x)} := by
      ext x
      change ε < (L n)⁻¹ * dist x (T x) ↔ ε * L n < dist x (T x)
      rw [←div_eq_inv_mul,lt_div_iff₀ (hL n)]
    let b := ((vWP * (L n)^4)⁻¹).toNNReal
    have hb : 0 < vWP * (L n)^4 :=
      mul_pos AnalyticClosure.actual_vWP_pos (pow_pos (hL n) 4)
    change (X n).measure {x : X n | ε < dist x (T x)} = _
    rw [he, show (X n).measure {x : OrbitSurface (Γ n) | ε*L n < dist x (T x)} =
        (b : ℝ≥0∞) * OrbitSurface.area (Γ n) {x | ε*L n < dist x (T x)} from
      Measure.smul_apply _ _ _]
    have hDepth := hArea (ε * L n) (mul_nonneg hε.le (hL n).le)
    change OrbitSurface.area (Γ n) {x | ε * L n < dist x (T x)} = _ at hDepth
    rw [hDepth,hCusps n]
    rw [← ENNReal.ofReal_coe_nnreal,show (b : ℝ)=(vWP*(L n)^4)⁻¹ from
      Real.coe_toNNReal _ (inv_nonneg.mpr hb.le),←ENNReal.ofReal_natCast]
    rw [←ENNReal.ofReal_mul (Nat.cast_nonneg (intermediateSize R α (L n)+1)),
      ←ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
    congr 1
    simp only [badTransportMass,Nat.cast_add,Nat.cast_one,neg_mul,div_eq_mul_inv]
    ring
  refine ⟨hMass,?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := η/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hErr := ((AnalyticClosure.actual_bad_transport_numeric R α ε hR hα hε).2.comp hScale).eventually
    (gt_mem_nhds hε)
  filter_upwards [hErr] with n hn
  let f : Y n → X n := Subtype.val
  let T : X n → Y n := originalSphereTrimProjection (Γ n) (o n)
  have hBound := rooted_gp_le_of_finite_projection (X n) (Y n) f
    (Isometry.of_dist_eq (fun _ _ => rfl)) rfl T
    (original_sphere_trim_projection_measurable (Γ n) (o n)) rfl ε hε.le (by
      change (X n).measure {x : X n | ε < dist x (originalSphereUnitCuspProjection (Γ n) x)} ≤ _
      rw [hMass n ε hε]
      exact ENNReal.ofReal_le_ofReal hn.le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (compact_gp_nonneg (X n) (Y n))]
  exact hBound.trans_lt (by dsimp [ε]; linarith)

/-- The untrimmed part of the intermediate-surface step of (21.4).
Given the compact GHP convergence of the native projected surfaces,
the very same raw area surfaces converge in local pointed GP. -/
theorem original_intermediate_local_gp_of_projected_ghp
    (R α : ℝ) (hR : 0<R) (hα : 0<α ∧ α<1)
    (Γ : ℕ → Subgroup SL(2,ℝ)) [∀ n, DiscreteTopology (Γ n)] [∀ n, IsCancelSMul (Γ n) ℍ]
    [∀ n, Fintype (ParabolicCuspClass (Γ n))]
    (o : (n : ℕ) → OrbitSurface (Γ n))
    (hFinite : ∀ n, OrbitSurface.area (Γ n) univ ≠ ⊤)
    (L : ℕ → ℝ) (hL : ∀ n, 0<L n) (hScale : Tendsto L atTop atTop)
    (hCusps : ∀ n, Fintype.card (ParabolicCuspClass (Γ n)) = intermediateSize R α (L n)+1)
    (Z : CompactPointedMeasured) :
    let X (n : ℕ) := scaledFullAreaProper (Γ n) (o n) (L n) (hL n)
    let Y (n : ℕ) := scaledIntermediateTrimPointedMeasured (Γ n) (o n) (hFinite n) (L n) (hL n)
    Tendsto (fun n => compactGHP (Y n).toPointedMeasured Z.toPointedMeasured) atTop (𝓝 0) →
      Tendsto (fun n => localGP (X n) Z.toProper) atTop (𝓝 0) := by
  intro X Y hProj
  let _ (n : ℕ) : IsFiniteMeasure (X n).measure := ⟨by
    change ((((vWP*(L n)^4)⁻¹).toNNReal : ℝ≥0∞) * OrbitSurface.area (Γ n) univ) < ⊤
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr (hFinite n))⟩
  apply (localGP_iff_null_sphere_ball_convergence X Z.toProper).mpr
  intro r _ hNull
  exact CompactBallRestriction.untrimmed_ball_gp_of_projected_ghp X Y Z r hNull
    (original_Y15_rooted_gp R α hR hα Γ o hFinite L hL hScale hCusps).2 hProj

end WP.V5.Brownian
