import Papers.WP.Proof.Local.RootedOrbitLinear.Orders
import Papers.WP.Proof.Local.PhysicalCarrierCounting.WPExpectation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.RootedOrbitLinear
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
include T S0

/-- Exact normalization of the TRUE physical carrier WP upper bound. Parent
mass positivity/finiteness and every child volume are internally identified. -/
theorem actual_probability_count_le_normalized_catalogue
    {g n : ℕ} (hg : WP.Stable g n) (hn : 1≤n)
    (beta : ∀X : G.Moduli g n (fun _=>0),
      Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (Amax W : ℝ)
    (SP : ∀X : G.Moduli g n (fun _=>0),
      SupportingPieceClassics (A.model g n X) (hcA g n X)) :
    (∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) Amax W) : ℝ≥0∞)
      ∂wpProbability G g n)≤
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          ((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
              (((eligibleRoots (T.cut o) (WP.V5.Stage1.JointTopology.eulerCap Amax)).card : ℝ≥0∞)*
                ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
                  ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  let M := WP.V5.Stage1.JointTopology.eulerCap Amax
  let V : ℝ≥0∞ := ENNReal.ofReal (cuspVolume G g n)
  have hv : 0<cuspVolume G g n :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hg hn
  have hmass : G.wpMeasure g n (fun _=>0) univ=V :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hg (fun _=>le_rfl))).symm
  have hV : V≠0 := ENNReal.ofReal_ne_zero_iff.mpr hv
  have hnorm (r : ℕ) (o : T.Orbit g n r) :
      V⁻¹*(∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
            ((T.cut o).boundaryLengths x.val c)))*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=
      ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
    rw [←lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV)]
    apply lintegral_congr
    intro x
    have hp : (∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
        ((T.cut o).boundaryLengths x.val c)))=ENNReal.ofReal ((T.cut o).volumeProduct G x.val) := by
      unfold MulticurveCutData.volumeProduct
      exact (ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)).symm
    have he : V⁻¹*(∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
        ((T.cut o).boundaryLengths x.val c)))=
        ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n) := by
      rw [hp,ENNReal.ofReal_div_of_pos hv,div_eq_mul_inv]
      exact mul_comm _ _
    calc
      _ = (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          (V⁻¹*∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
            ((T.cut o).boundaryLengths x.val c))))*∏e,ENNReal.ofReal (x.val e) := by ac_rfl
      _ = _ := by rw [he]
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hmass]
  refine (mul_le_mul' le_rfl
    (WP.V5.Stage1.PhysicalCount.actual_physical_count_wp_le_catalogue A T hcA W0 S0 hg beta
      hLabels h11 h20 Amax W SP)).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  calc
    _ = (r.factorial : ℝ≥0∞)⁻¹*∑o : T.Orbit g n r,
        ((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          (V⁻¹*∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
            (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
              ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
                ((T.cut o).boundaryLengths x.val c)))*∏e,ENNReal.ofReal (x.val e)
                  ∂positiveLengthMeasure) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _ho
      ac_rfl
    _ = _ := by simp_rw [hnorm];rfl

/-- Actual area/perimeter bounded physical carriers have O(g) WP mean,
with C and the genus cutoff chosen BEFORE all g,n, matching source label
dictionaries and supporting-piece creators. Positive compact density only. -/
theorem actual_bounded_physical_carrier_count_positive_compact_linear
    (Amax W ell U : ℝ) (hW : 0≤W) (hell : 0<ell) (hLU : ell≤U) :
    ∃ (C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (hstable : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      ∀beta : ∀X : G.Moduli g n (fun _=>0),
        Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group,
      ∀_hLabels : SourceLabelsAgree A hcA beta W0 hstable,
      ∀SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hcA g n X),
      (∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) Amax W) : ℝ≥0∞)
        ∂wpProbability G g n)≤ENNReal.ofReal (C*(g : ℝ)) := by
  obtain ⟨C,N0,hC,hN0,hb⟩ := actual_all_orders_positive_compact_linear P G H T
    (WP.V5.Stage1.JointTopology.eulerCap Amax) W ell U hW hell hLU
  refine ⟨C,max 3 N0,hC,le_max_left _ _,?_⟩
  intro g n hstable hg hd beta hLabels SP
  have hg3 : 3≤g := (le_max_left _ _).trans hg
  have hgp : (0 : ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hn : 1≤n := by
    have hh : 0<(n : ℝ) := (mul_pos hell hgp).trans_le ((le_div_iff₀ hgp).mp hd.1)
    exact_mod_cast hh
  have hi := actual_probability_count_le_normalized_catalogue A T hcA W0 S0
    hstable hn beta hLabels
    (by intro he;have := congrArg Prod.fst he;omega)
    (by intro he;have := congrArg Prod.fst he;omega) Amax W SP
  exact hi.trans (hb g n ((le_max_right _ _).trans hg) hd)

end WP.V5.Stage1.RootedOrbitLinear
