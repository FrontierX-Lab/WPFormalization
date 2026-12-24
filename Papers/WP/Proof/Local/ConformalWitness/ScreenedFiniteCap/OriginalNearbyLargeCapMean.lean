import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNearbyLargeCapCount

/-! Uniform large-type cutoff removal in the actual original near-waist
means, charged to the original WP large-cap waist intensity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.ParabolicMean
open WP.V5.Local.SurfaceRooting WP.V5.Stage1.TrueCutRecording WP.V5.RawFibre
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The expected number of actual nearby original waists with large
finite planar cap type can be made uniformly small. -/
theorem actual_wp_native_near_large_cap_mean_uniform_small
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (S : ClassicalBorderedSlices W₀)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hdens : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (d L r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ m in atTop,
      (∫⁻ Γ, nativeNearbyLargeCapCount K d L r Γ
        ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ENNReal.ofReal ε := by
  let t := 2 * L * Real.sinh r
  have ht : 0 ≤ t := mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hr)
  obtain ⟨K,hK⟩ := originalX1CandidateMajorant_eventually_small A hc T MI W₀ S gs ns hs hg
    lam hlam hdens L hL (ε/(t+1)) (div_pos hε (by positivity))
  refine ⟨K,?_⟩
  filter_upwards [hK] with m hm
  let g := gs m
  let n := ns m
  let t₀ := hs m
  let l (X : G.Moduli g n (fun _ => 0)) :=
    WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface
  let (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (l X).group :=
    WP.V5.Stage1.CoherentLift.source_lift_discrete (A.model g n X).surface (l X)
  let (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (l X).group ℍ :=
    WP.V5.Stage1.CoherentLift.source_lift_free (A.model g n X).surface (l X)
  let N := nativeNearbyLargeCapCount K d L r
  let W (X : G.Moduli g n (fun _ => 0)) := originalX1CandidateWaists A hc W₀ t₀ X K L
  let F := originalX1CandidateMajorant A hc W₀ t₀ K L
  have hLen (X : G.Moduli g n (fun _ => 0)) (c : Classes.Primitive (l X).group) (h : c ∈ W X) :
      Classes.length (l X).group c ≤ L := by
    obtain ⟨σ,_,he⟩ := (mem_originalX1CandidateWaists A hc W₀ t₀ X K L c).mp h
    rw [←he,nativeTuple,WP.V5.Stage1.CoherentLift.primitiveEquiv_length]
    exact σ.property.2.2.2 0
  have h := surfaceRootedWPLaw_waist_count_fibre_area_le_of_count_majorant SB g n t₀ l
    N (measurable_nativeNearbyLargeCapCount K d L r) W r L hr hL hLen F hm.1
    (fun X => originalX1CandidateWaists_card_le A hc W₀ t₀ X K L)
    (fun X f => actual_frame_large_cap_count_le_candidate_sum A hc W₀ t₀ X f K d L r)
  apply h.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  change t * (∫ X, F X ∂wpProbability G g n) / physicalArea g n < ε
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hm.2 ht).trans_lt ?_
  rw [mul_div_assoc',div_lt_iff₀ (show 0 < t+1 by positivity)]
  nlinarith only [hε]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
