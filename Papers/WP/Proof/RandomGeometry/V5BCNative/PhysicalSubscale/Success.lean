import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalSubscale.Diagonal

/-! The actual same-prefix negative edge excludes every smaller ball;
no new rooted-ball restriction or normalization hypothesis is needed. -/
noncomputable section
open MeasureTheory Set Filter
namespace WP.V5.Brownian.BC.PhysicalSubscale
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV PhysicalLabelCutoff
open WP.V5.Brownian.BC.Geometry

lemma actual_success_smaller_ballMatch (δ α : ℝ) (n : ℕ)
    (r : ℝ) (hr : 0<r) (hle : r≤α*Real.sqrt (Real.sqrt (n : ℝ)))
    (hdepth : cutoffDepth δ n<floorSqrtDepth δ n) (p : CodeJoined)
    (hcomp : SampleBallComparison n (floorSqrtDepth δ n) p)
    (hp : p∉couplingFailure δ α n) : BallMatch r hr p := by
  classical
  have hgood : p∉originalMismatch n (floorSqrtDepth δ n) := fun h => hp (Or.inl (Or.inl h))
  have hbad : ¬∀ k≤cutoffDepth δ n,
      -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootCutLength p.2.1≤trajectoryLabel p.2.2.val k :=
    fun h => hp (Or.inl (Or.inr h))
  push Not at hbad
  obtain ⟨k,hk,hneg⟩ := hbad
  cases hC : p.2.1 with
  | inl u =>
    cases u
    exact False.elim (hp (Or.inr hC))
  | inr C =>
    refine ⟨C,hC,?_⟩
    intro GF GI
    have hNeg : trajectoryLabel p.2.2.val k < -6*r-
          2*DecorationPath.cutLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ := by
      rw [hC,rootCutLength_live] at hneg
      dsimp only [completeCutLength] at hneg
      linarith
    exact hcomp C hC hgood k (hk.trans_lt hdepth) r hr hNeg GF GI

end WP.V5.Brownian.BC.PhysicalSubscale
