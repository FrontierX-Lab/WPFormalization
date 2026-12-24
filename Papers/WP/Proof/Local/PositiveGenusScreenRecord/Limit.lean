import Papers.WP.Proof.Local.PositiveGenusScreenRecord.SourceLaw
import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Mean
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Support

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Topology
namespace WP.V5.Local.ScreenRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.PositiveEnvelope
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.SurfaceRooting
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.FinitePrimitive
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} (SB : SourceBundle A hc) (W0 : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W0) (T : MulticurveTopology.{u,v,w,z} G H)

include W0 Slices in
/-- Genuine prelimit rarity of the ORIGINAL alternating screen under the
ORIGINAL WP/area-angle subgroup law. The finite-positive-density nonleading
estimate, same actual carrier geometry and true frame disintegration produce
the limit; no hzero, positive-genus count estimate or variance is a premise. -/
theorem actual_source_alternating_screen_probability_tendsto_zero
    (MI : MirzakhaniIntegration G H T)
    (gs ns : ℕ→ℕ) (hs : ∀k,Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam)) (N : ℕ) :
    Tendsto (fun k=>(surfaceRootedWPLaw SB (gs k) (ns k) (hs k)
      {Gamma | alternatingPair Gamma N}).toReal) atTop (𝓝 0) := by
  let SP:=fun k (X : G.Moduli (gs k) (ns k) (fun _=>0))=>
    originalSupportingPieces (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)
      (chosenSourceLift (A.model (gs k) (ns k) X).surface)
  have hweighted:=actual_positive_physical_fibre_normalized_mean_zero W0 Slices T MI
    (N:ℝ) (Nat.cast_nonneg N) (screenTypeCap N) (screenTypeCap N)
    (80*(N:ℝ)) (by positivity) gs ns hs hg lam hlam hd SP
  have hevent : Tendsto (fun k=>surfaceRootedWPLaw SB (gs k) (ns k) (hs k)
      {Gamma | alternatingPair Gamma N}) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro eps heps
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hweighted eps heps] with k hk
    exact (actual_source_screen_mass_le_positive_fibres SB W0 (gs k) (ns k) (hs k) N (SP k)).trans hk
  exact ENNReal.tendsto_toReal (by simp) |>.comp hevent

end WP.V5.Local.ScreenRecord
