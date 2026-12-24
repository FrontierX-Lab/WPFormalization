import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Source
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue

/-! Once-only classification of the ACTUAL ordered windows by their
actual descriptor isomorphism class. T is only the finite numerical
catalogue; no orbitMem or arbitrary weak-T cut geometry is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.AHCommonMinimum WP.V5.AHPairCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Every actual ordered two-root window is counted ONCE in the finite
numeric descriptor catalogue. All physical root weights and loop/seam
germs remain those of the original actual descriptor. -/
theorem actual_pair_window_sum_eq_shapes
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n r:ℕ}
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (W:ℝ) (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x)
    (X:G.Moduli g n (fun _=>0)):
    (∑'sigma:Window (A.model g n X) r W,
      windowPairOrbitalSum (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma Mcap f q T S)=
    ∑o:Top.Orbit g n r,actualPairShapeSum A hcA (Top.cut o) W beta Mcap f q T S X:=by
  unfold actualPairShapeSum
  conv_rhs=>rw [←tsum_fintype (L:=SummationFilter.unconditional _),ENNReal.tsum_comm]
  apply tsum_congr
  intro sigma
  conv_rhs=>rw [tsum_fintype]
  obtain ⟨o,ho,huniq⟩:=WP.V5.Stage1.TrueCutExpectation.exists_unique_catalogue
    A Top hcA X (beta X) sigma
  rw [Finset.sum_eq_single o]
  · rw [ite_eq_left ho]
    exact window_pair_orbital_eq_ofReal (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma Mcap f q T S hf hq
  · intro p _hp hpo
    exact ite_eq_right (fun hp=>hpo (huniq p hp))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ o))

end WP.V5.AHPairWindows
