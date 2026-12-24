import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProjectedProperLaw
import Papers.WP.Proof.Geometry.ActualUnitCuspLocalizedTail
import Papers.WP.Proof.Geometry.CompactBallRestriction.LocalizedProjectionGP

/-! The raw and projected ball costs on the identical actual infinite
or finite surface at the paper's physical metric and area units. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped NNReal ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry.CompactBallRestriction

/-- The effect of retaining untrimmed area on the same scaled proper
surface is bounded by a radial shell and the original exponential depth
tail in a larger projected window. The root is kept on both carriers. -/
theorem actual_scaled_raw_ball_gp_le_projection_shell (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hT : Measurable T) (hCan : IsUnitCuspProjector Γ T) (hC : IsClosed (range T))
    (hMass : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T))
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) (r : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (hRoot : a * dist o (T o) ≤ 1) :
    let X := scaleProper a ha b (fullAreaProper Γ o)
    let Y := scaleProper a ha b (properProjectedUnit Γ T hC hMass o)
    ENNReal.ofReal (Real.exp (-(δ/2/a))) * Y.measure (closedBall Y.root (2*(r:ℝ)+1)) ≤
        ENNReal.ofReal (δ/2) →
      compactGP (X.closedBall r).toPointedMeasured (Y.closedBall r).toPointedMeasured ≤
        2*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
  intro X Y hBad
  let μ := OrbitSurface.area Γ
  let K := range T ∪ {o}
  let hK : MeasurableSet K := (hC.union isClosed_singleton).measurableSet
  let j : Y → X := Subtype.val
  have hJ : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK
  have hIso : Isometry j := Isometry.of_dist_eq (fun _ _ => rfl)
  let f (x : X) : Y := ⟨T x,Or.inl (mem_range_self x)⟩
  have hF : Measurable f := by
    have hTx : Measurable (fun x : X => T x) := hT
    exact hTx.subtype_mk
  have hProjMap : Y.measure.map j = (b : ℝ≥0∞) • μ.map T := by
    change (((b : ℝ≥0∞) • (μ.map T).comap j).map j) = _
    rw [Measure.map_smul _ hJ.measurable.aemeasurable,hJ.map_comap]
    congr 1
    rw [show range j = K from Subtype.range_coe,Measure.restrict_map hT hK,
      show T ⁻¹' K = univ from eq_univ_of_forall (fun x => Or.inl (mem_range_self x)),
      Measure.restrict_univ]
  have hMap : X.measure.map f = Y.measure := by
    apply hJ.map_injective
    rw [Measure.map_map hJ.measurable hF,hProjMap]
    change (((b : ℝ≥0∞) • μ).map T) = _
    exact Measure.map_smul _ hT.aemeasurable
  let R : ℝ≥0 := 2*r+1
  have hR : (R : ℝ) = 2*(r:ℝ)+1 := by simp [R]
  have hCover : closedBall X.root (r:ℝ) ⊆ f ⁻¹' closedBall Y.root (R:ℝ) := by
    intro x hx
    change a * dist (T x) o ≤ (R:ℝ)
    have hx' : (@closedBall (OrbitSurface Γ) inferInstance o ((r:ℝ)/a)) x := by
      let X₀ := fullAreaProper Γ o
      have hOld : x ∈ @closedBall (scaleProper a ha b X₀)
          (scaleProper a ha b X₀).metric.toPseudoMetricSpace X₀.root (r:ℝ) := hx
      rw [scaleProper_closedBall a ha b X₀ X₀.root (r:ℝ)] at hOld
      exact hOld
    have hNear := actual_unit_projector_feet_in_ball Γ T hCan o ((r:ℝ)/a) hx'
    change dist (T x) o ≤ 2*((r:ℝ)/a) + dist o (T o) at hNear
    have he : a*(2*((r:ℝ)/a)+dist o (T o)) = 2*(r:ℝ)+a*dist o (T o) := by
      field_simp
    rw [hR]
    calc
      _ ≤ a*(2*((r:ℝ)/a)+dist o (T o)) := mul_le_mul_of_nonneg_left hNear ha.le
      _ = 2*(r:ℝ)+a*dist o (T o) := he
      _ ≤ _ := by linarith only [hRoot]
  have hB : Y.measure (closedBall Y.root (R:ℝ)) =
      (b:ℝ≥0∞) * (μ.map T) (closedBall o ((R:ℝ)/a)) := by
    let V : Set (OrbitSurface Γ) := closedBall o ((R:ℝ)/a)
    have hVm₀ : MeasurableSet V :=
      (isClosed_closedBall (x := o) (ε := ((R:ℝ)/a))).measurableSet
    have hVm : @MeasurableSet X X.measurable V := hVm₀
    have h := congrArg (fun η : Measure X => η V) hProjMap
    change (Y.measure.map j) V = ((b:ℝ≥0∞) • μ.map T) V at h
    rw [Measure.map_apply hJ.measurable hVm,Measure.smul_apply,smul_eq_mul] at h
    have hSet : closedBall Y.root (R:ℝ) = j ⁻¹' V := by
      let Y₀ := properProjectedUnit Γ T hC hMass o
      change @closedBall (scaleProper a ha b Y₀) (scaleProper a ha b Y₀).metric.toPseudoMetricSpace
        Y₀.root (R:ℝ) = j ⁻¹' V
      rw [scaleProper_closedBall a ha b Y₀ Y₀.root (R:ℝ)]
      rfl
    exact (congrArg Y.measure hSet).trans h
  have hTail : X.measure {x | δ/2 < dist x (j (f x)) ∧ f x ∈ closedBall Y.root (R:ℝ)} ≤
      ENNReal.ofReal (δ/2) := by
    let V := closedBall o ((R:ℝ)/a)
    have h := actual_unit_projector_localized_displacement_tail Γ T hCan (δ/2/a)
      (div_nonneg (by positivity) ha.le) V isClosed_closedBall.measurableSet
    have he : ({x : X | δ/2 < dist x (j (f x)) ∧ f x ∈ closedBall Y.root (R:ℝ)} : Set (OrbitSurface Γ)) =
        {x | δ/2/a < dist x (T x) ∧ T x ∈ V} := by
      ext x
      change (δ/2 < a*dist x (T x) ∧ a*dist (T x) o ≤ (R:ℝ)) ↔
        (δ/2/a < dist x (T x) ∧ dist (T x) o ≤ (R:ℝ)/a)
      rw [div_lt_iff₀ ha,le_div_iff₀ ha,mul_comm (dist x (T x)) a,mul_comm (dist (T x) o) a]
    change ((b : ℝ≥0∞) • μ) _ ≤ _
    rw [he,Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ (b : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(δ/2/a))) * (μ.map T) V) :=
        mul_le_mul_of_nonneg_left h bot_le
      _ = ENNReal.ofReal (Real.exp (-(δ/2/a))) * Y.measure (closedBall Y.root (R:ℝ)) := by
        rw [hB]
        ac_rfl
      _ ≤ _ := by rwa [hR]
  have hRR : r ≤ R := by
    change r ≤ 2*r+1
    rw [two_mul]
    exact (show r ≤ r+r from le_self_add).trans le_self_add
  have hjRoot : j Y.root = X.root := rfl
  exact compactGP_ball_le_localized_projection X Y j hIso hjRoot f hF hMap r R hRR hCover δ hδ hTail

end WP.V5.Brownian
