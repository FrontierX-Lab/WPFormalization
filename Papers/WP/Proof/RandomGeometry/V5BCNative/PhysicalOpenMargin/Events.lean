import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalOpenMargin.Margin
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Support

/-! The SAME successful actual source sample admits a measured ambient-ball
isometry at a STRICTLY larger radius. This is an OWN consequence of the
strict negative-label event, not an added geometry/source field. -/
noncomputable section
open MeasureTheory Set Filter
namespace WP.V5.Brownian.BC.PhysicalOpenMargin
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV
open PhysicalLabelCutoff FiniteUniformRootMark
open SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel
open WP.V5.Brownian.BC.Geometry

lemma actual_success_larger_ballMatch (δ α : ℝ) (n : ℕ) (hn : 0 < n) (hα : 0 < α)
    (hdepth : cutoffDepth δ n < floorSqrtDepth δ n) (p : CodeJoined)
    (hcomp : SampleBallComparison n (floorSqrtDepth δ n) p)
    (hp : p ∉ couplingFailure δ α n) :
    ∃ s : ℝ, α*Real.sqrt (Real.sqrt (n : ℝ)) < s ∧
      ∃ hs : 0 < s, BallMatch s hs p := by
  classical
  have hr : 0 < α*Real.sqrt (Real.sqrt (n : ℝ)) :=
    mul_pos hα (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
  have hgood : p ∉ originalMismatch n (floorSqrtDepth δ n) := fun h => hp (Or.inl (Or.inl h))
  have hbad : ¬∀ k ≤ cutoffDepth δ n,
      -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootCutLength p.2.1 ≤ trajectoryLabel p.2.2.val k :=
    fun h => hp (Or.inl (Or.inr h))
  push Not at hbad
  obtain ⟨k,hk,hneg⟩ := hbad
  cases hC : p.2.1 with
  | inl u =>
    cases u
    exact False.elim (hp (Or.inr hC))
  | inr C =>
    have hNeg : trajectoryLabel p.2.2.val k < -6*(α*Real.sqrt (Real.sqrt (n : ℝ)))-
        2*DecorationPath.cutLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ := by
      rw [hC,rootCutLength_live] at hneg
      dsimp only [completeCutLength] at hneg
      convert hneg using 1; ring
    obtain ⟨s,hrs,hs,hNs⟩ := negative_label_margin _ _ _ hr hNeg
    refine ⟨s,hrs,hs,C,hC,?_⟩
    intro GF GI
    exact hcomp C hC hgood k (hk.trans_lt hdepth) s hs hNs GF GI

/-- The exact selected shared path gives the original strict negative-label
margin, on the original complete-root and finite-Code comparison. -/
theorem actual_success_larger_ballMatch_at_route_length (F : ClassicalFiniteGeometrySource)
    (δ α : ℝ) (n : ℕ) (hn : 0<n) (hα : 0<α)
    (hdepth : cutoffDepth δ n<floorSqrtDepth δ n) (p : CodeJoined)
    (hs : forestLeafCount p.1.1.2=n)
    (hchild : unmarkedTag p.1.2=selectedChildTag (jointCode n p.1.1.2))
    (hsupp : ForestCellSupport p.1.1.2)
    (hp : p∉couplingFailureAtRouteLength δ α n) :
    ∃ s : ℝ, α*Real.sqrt (Real.sqrt (n : ℝ)) < s ∧
      ∃ hs : 0 < s, BallMatch s hs p := by
  classical
  have hr : 0 < α * Real.sqrt (Real.sqrt (n : ℝ)) :=
    mul_pos hα (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
  have hgood : p∉originalMismatch n (floorSqrtDepth δ n) := fun h => hp (Or.inl (Or.inl h))
  have hbad : ¬∀ k≤cutoffDepth δ n,
      -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootDecorationRouteLength p.2.1≤trajectoryLabel p.2.2.val k :=
    fun h => hp (Or.inl (Or.inr h))
  push Not at hbad
  obtain ⟨k,hk,hneg⟩ := hbad
  cases hC : p.2.1 with
  | inl u =>
    cases u
    exact False.elim (hp (Or.inr hC))
  | inr C =>
    have hNeg : trajectoryLabel p.2.2.val k <
        -6*(α*Real.sqrt (Real.sqrt (n : ℝ)))-
          2*DecorationPath.decorationRouteLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ := by
      rw [hC] at hneg
      change _ < -6*α*Real.sqrt (Real.sqrt (n : ℝ))-
        2*DecorationPath.decorationRouteLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ at hneg
      convert hneg using 1;ring
    obtain ⟨s,hrs,hsPos,hNs⟩ := negative_label_margin _ _ _ hr hNeg
    refine ⟨s,hrs,hsPos,C,hC,?_⟩
    intro GF GI
    exact actual_good_prefix_negative_label_measured_balls_at_route_length F n _ p C hC hs hchild
      hgood hsupp k (hk.trans_lt hdepth) s hsPos hNs GF GI

end WP.V5.Brownian.BC.PhysicalOpenMargin
