import Papers.WP.Proof.Local.PositiveGenusStarCount.Carriers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveStarCount
open WP.External.ShortSupportingPieceGeometry WP.V5.Local.SupportConjugation
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.LabelledPositiveCount WP.V5.Local.ParabolicMean WP.V5.RawFibre
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- Actual record multiplicities, not merely the union of their images. -/
def actualPositiveStarCount {g n : ℕ} (hs : Stable g n) (K M : ℕ) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑'_q : PositiveStars (A.model g n X) (hc g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
    (sourceCuspEquiv W0 g n hs X) K M W,(1:ℝ≥0∞)

include Slices in
/-- The area-normalized upper integral of the actual full bounded positive
record count tends to zero. No measurability of a chosen descriptor is assumed;
monotonicity compares it with the genuine measurable all-graph majorant. -/
theorem actual_positive_star_normalized_mean_zero
    (MI : MirzakhaniIntegration G H T) (K M : ℕ) (W : ℝ) (hW : 0≤W)
    (gs ns : ℕ→ℕ) (hs : ∀k,Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun k=>ENNReal.ofReal ((physicalArea (gs k) (ns k))⁻¹)*
      ∫⁻X,actualPositiveStarCount W0 (hs k) K M W X ∂wpProbability G (gs k) (ns k))
      atTop (𝓝 0) := by
  have hgraph:=actual_all_labelled_positive_count_mean_zero W0 Slices T MI
    K M W hW gs ns hs hg lam hlam hd
  apply ENNReal.tendsto_nhds_zero.mpr
  intro eps heps
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hgraph eps heps,
    hg.eventually_ge_atTop (2*(M+K+1)+(K+1)+16)] with k hk hlarge
  apply le_trans _ hk
  apply mul_le_mul_right
  apply lintegral_mono
  intro X
  exact actual_positive_star_count_le_all_graph_count W0 T (hs k) K M W X hlarge

include Slices in
/-- The same vanishing upper expectation holds for the ORIGINAL physical
carrier family of any normal supporting-piece creator, retaining multiplicity. -/
theorem actual_positive_carrier_normalized_mean_zero
    (MI : MirzakhaniIntegration G H T) (K M : ℕ) (W : ℝ) (hW : 0≤W)
    (gs ns : ℕ→ℕ) (hs : ∀k,Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam))
    (SP : ∀k (X : G.Moduli (gs k) (ns k) (fun _=>0)),
      SupportingPieceClassics (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)) :
    Tendsto (fun k=>ENNReal.ofReal ((physicalArea (gs k) (ns k))⁻¹)*
      ∫⁻X,∑'_Y : PositiveCarriers (A.model (gs k) (ns k) X) (hc (gs k) (ns k) X)
        (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model (gs k) (ns k) X).surface)
        (sourceCuspEquiv W0 (gs k) (ns k) (hs k) X) (SP k X) K M W,(1:ℝ≥0∞)
        ∂wpProbability G (gs k) (ns k)) atTop (𝓝 0) := by
  have hstar:=actual_positive_star_normalized_mean_zero W0 Slices T MI
    K M W hW gs ns hs hg lam hlam hd
  apply ENNReal.tendsto_nhds_zero.mpr
  intro eps heps
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hstar eps heps] with k hk
  apply le_trans _ hk
  apply mul_le_mul_right
  exact lintegral_mono (fun X=>positive_carrier_count_le_star_count _ _ _ _ (SP k X) K M W)


end WP.V5.Local.PositiveStarCount
