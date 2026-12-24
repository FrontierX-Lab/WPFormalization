import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Sums

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.Local.PositiveEnvelope
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.PositiveStarCount WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.LabelledPositiveCount
open WP.V5.Local.ParabolicMean WP.V5.RawFibre WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H)

include Slices in
/-- The ORIGINAL physical frame fibre sum over every bounded positive-genus
carrier has vanishing area-normalized upper WP expectation. It preserves
carrier multiplicities and uses no full-cover finite-area or variance input. -/
theorem actual_positive_physical_fibre_normalized_mean_zero
    (MI : MirzakhaniIntegration G H T) (R : ℝ) (hR : 0≤R)
    (K M : ℕ) (W : ℝ) (hW : 0≤W)
    (gs ns : ℕ→ℕ) (hs : ∀k,Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam))
    (SP : ∀k (X : G.Moduli (gs k) (ns k) (fun _=>0)),
      SupportingPieceClassics (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)) :
    Tendsto (fun k=>ENNReal.ofReal ((physicalArea (gs k) (ns k))⁻¹)*
      ∫⁻X,positivePhysicalFibreSum (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)
        (SB.regularity (gs k) (ns k) (hs k) X)
        (chosenSourceLift (A.model (gs k) (ns k) X).surface)
        (sourceCuspEquiv W0 (gs k) (ns k) (hs k) X) (SP k X) R K M W
        ∂wpProbability G (gs k) (ns k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩:=uniform_positive_physical_sum_bound.{u,w} R hR K M W hW
  have hcount:=actual_positive_carrier_normalized_mean_zero W0 Slices T MI
    K M W hW gs ns hs hg lam hlam hd SP
  have ht : Tendsto (fun k=>C*(ENNReal.ofReal ((physicalArea (gs k) (ns k))⁻¹)*
      ∫⁻X,∑'_Y : PositiveCarriers (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)
        (chosenSourceLift (A.model (gs k) (ns k) X).surface)
        (sourceCuspEquiv W0 (gs k) (ns k) (hs k) X) (SP k X) K M W,(1:ℝ≥0∞)
        ∂wpProbability G (gs k) (ns k))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hcount (Or.inr hC)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro eps heps
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht eps heps] with k hk
  apply le_trans _ hk
  have hi:=lintegral_mono (μ:=wpProbability G (gs k) (ns k)) (fun X=>
    hbound (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)
      (SB.regularity (gs k) (ns k) (hs k) X)
      (chosenSourceLift (A.model (gs k) (ns k) X).surface) (ns k)
      (sourceCuspEquiv W0 (gs k) (ns k) (hs k) X) (SP k X))
  rw [lintegral_const_mul' C _ hC] at hi
  exact (mul_le_mul_right hi (ENNReal.ofReal ((physicalArea (gs k) (ns k))⁻¹))).trans_eq
    (mul_left_comm _ _ _)

end WP.V5.Local.PositiveEnvelope
