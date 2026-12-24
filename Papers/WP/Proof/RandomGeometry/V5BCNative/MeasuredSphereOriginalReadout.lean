import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereCommonCostLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualAreaTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourSamples
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.BadTransportNumeric

/-! Read the conditional weak limit (Y.13) on the original compact
WP orbit trimming and the original scaled area-rooted Brownian sphere.
Only the common labelled coupling supplied by the source is an input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology unitInterval

namespace WP.V5.Brownian

open Set Filter MeasureTheory WP.V5.MeasuredGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

/-- The scaled duration-one measured sphere, rooted at its actual contour
sample. Only distances are scaled by the Brownian WP factor. -/
def originalMeasuredSphereLimitAt (c : ℝ) (hc : 0<c) (w : LifetimeLabelPaths) (t : I) :
    CompactPointedMeasured := by
  let X := finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous
  let Y : CompactPointedMeasured :=
    { X with toPointedMeasured := { X.toPointedMeasured with root := unitContourProjection w t } }
  exact ⟨(scaleProper c hc 1 Y.toProper).toPointedMeasured,Y.compact,by
    change IsFiniteMeasure ((1:ℝ≥0) • Y.measure)
    infer_instance⟩

/-- The exact finite orbit and Brownian-sphere readouts in (Y.13), with the
paper's shrinking distance scale and normalized projected area. The
independent volume root is built from the literal joint path–time marginal. -/
theorem original_finite_sphere_ghp_law_of_source_coupling
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ωs n → Subgroup SL(2,ℝ))
    [∀ n w, DiscreteTopology (Γ n w)] [∀ n w, IsCancelSMul (Γ n w) ℍ]
    [∀ n w, Fintype (ParabolicCuspClass (Γ n w))]
    (hArea : ∀ n w, OrbitSurface.area (Γ n w) univ ≠ ⊤)
    (o : ∀ n w, OrbitSurface (Γ n w))
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ωs n → LifetimeLabelPaths) (time : ∀ n, Ωs n → I)
    (hJoint : ∀ n, Measurable (fun w => (code n w,time n w)))
    (hSource : ∀ n, (P n).map (fun w => (code n w,time n w)) =
      S.toMeasure.prod (volume : Measure I)) :
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0<s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X (n : ℕ) (w : Ωs n) :=
      originalSphereScaledTrimPointedMeasured (Γ n w) (o n w) (hArea n w) (s n) (hs n)
    let R (w : LifetimeLabelPaths × I) := originalMeasuredSphereLimitAt cWP AnalyticClosure.actual_cWP_pos w.1 w.2
    let Y (n : ℕ) (w : Ωs n) := R (code n w,time n w)
    ∀ hX : (∀ n, Measurable (fun w => toCompactGHP (X n w))),
    ∀ _hR : Measurable (fun w => toCompactGHP (R w)),
    ∀ m : (∀ n w, MetricSpace (X n w ⊕ Y n w)),
    (∀ n w, CompatibleSumMetric (X n w).toPointedMeasured (Y n w).toPointedMeasured (m n w)) →
    (∀ ε > 0, Tendsto (fun n => P n
      {w | ε < commonAmbientGHPCost (X n w).toPointedMeasured (Y n w).toPointedMeasured (m n w)})
        atTop (𝓝 0)) →
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (fun w => toCompactGHP (X n w)),
        (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) :=
      ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP (R w)))) := by
  intro s hs X R Y hX hR m hM hCost
  let V : ProbabilityMeasure (LifetimeLabelPaths × I) :=
    ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
  let ν := V.map (fun w => toCompactGHP (R w))
  have hY (n : ℕ) : Measurable (fun w => toCompactGHP (Y n w)) := hR.comp (hJoint n)
  have hLaw (n : ℕ) : (P n).map (fun w => toCompactGHP (Y n w)) = ν.toMeasure := by
    change (P n).map ((fun w => toCompactGHP (R w)) ∘ fun w => (code n w,time n w)) = _
    rw [← Measure.map_map hR (hJoint n),hSource n]
    exact (ProbabilityMeasure.toMeasure_map V).symm
  exact finite_sphere_compact_ghp_law_of_common_cost P X Y hX hY ν hLaw m hM hCost

end WP.V5.Brownian
