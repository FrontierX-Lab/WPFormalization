import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutCover
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels
import Papers.WP.Proof.Critical.CutOrbitEnvelope
import Papers.WP.Proof.Local.SourceWPOuterAssembly.CasesIntegral

/-! The complete actual nonleading marked-waist Window sum has linear
weighted WP expectation, uniformly over bounded Borel rooted tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.RawFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LeadingLimit
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.CoefficientsVolume
open WP.Geometry.HyperbolicCusps WP.V5.OuterAssembly

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

variable {g n : ℕ} (hs : WP.Stable g n)

/-- The rank-r original ordered Window sum of the actual mixed stratum. -/
def originalMixedExteriorRankSum (r M : ℕ) (W R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' σ : Window (A.model g n X) r W,
    mixedWindowSum (A.model g n X) (hcA g n X) (SB.regularity g n hs X)
      (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W0 g n hs X) M R j f q σ

private theorem ordered_measure_finite (r : ℕ) (W : ℝ) :
    orderedLengthMeasure r W univ ≠ ⊤ := by
  have he : MeasurableEmbedding (Subtype.val : PositiveLengths r → (Fin r → ℝ)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r)
  rw [orderedLengthMeasure,Measure.restrict_apply_univ,positiveLengthMeasure,he.comap_apply]
  have hSub : Subtype.val '' physicalBox r W ⊆ Icc (fun _ : Fin r => (0 : ℝ)) (fun _ => W) := by
    rintro x ⟨s,hs',rfl⟩
    exact ⟨fun i => (s.property i).le,hs'⟩
  exact (lt_of_le_of_lt (measure_mono hSub) isCompact_Icc.measure_lt_top).ne

private theorem positive_lengths_box_measurable (r : ℕ) (W : ℝ) :
    MeasurableSet (physicalBox r W) := by
  change MeasurableSet {x : PositiveLengths r | ∀ e,x.val e ≤ W}
  rw [ofPred_forall]
  exact MeasurableSet.iInter (fun e =>
    measurableSet_le ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)

include T S0 in
/-- At every fixed rank, the actual weighted mixed nonleading Window
statistic has (O(g)) expected mass. All choices of Borel tests follow
the constant and the large-genus threshold. -/
theorem original_mixed_exterior_rank_mean_linear_bound
    (r M : ℕ) (W R : ℝ) (hW : 0 ≤ W) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : ℝ → ℝ≥0∞), Measurable q →
        ∀ K J : ℝ, 0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, q t ≤ ENNReal.ofReal J) →
        let Z := originalMixedExteriorRankSum A hcA W0 (hst m) r M W R j
          (fun a => ENNReal.ofReal (extendWindowTest f.val a)) q
        Measurable Z ∧ (∫⁻ X, Z X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨U,hU,hSlice⟩ := mixed_child_integral_le_cut_volume W0 S0 M R W hR hW j hj
  obtain ⟨D,hD,hVolume⟩ := mixed_cut_multiplicity_volume_linear_bound T r M W hW gs ns hg lam hlam hd
  let ν := orderedLengthMeasure r W
  let V := (ν univ).toReal
  have hν := ordered_measure_finite r W
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C := U*D*W^r*V
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hVolume,hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1] with m hm hg₃ hn₁
  intro f q hq K J hK hJ hf hqJ
  let g := gs m
  let n := ns m
  let st := hst m
  let β := sourceCuspEquiv W0 g n st
  let fN := fun a => ENNReal.ofReal (extendWindowTest f.val a)
  have hfN : Measurable fN := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  let A₀ (o : T.Orbit g n r) :=
    mixedClassifiedWindowSum (SB:=SB) A hcA (T.cut o) W β st M R j fN q
  let B₀ (o : T.Orbit g n r) (x : PositiveLengths r) :=
    ∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
      mixedCutObservable W0 S0 (T.cut o) (T.cut_stable o) M R j fN hfN q ⟨x,Y⟩
        ∂pieceWP (G:=G) (T.cut o) x.val
  let res (x : PositiveLengths r) := ∏ e, ENNReal.ofReal (x.val e)
  have hres : Measurable res := Finset.measurable_prod _
    (fun e _ => ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
  have h11 : (g,n) ≠ (1,1) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have he := (Prod.mk.inj h).1; omega
  have hLaw (o : T.Orbit g n r) := mixedClassifiedWindowSum_wp_formula
    A hcA W0 S0 (T.cut o) W β (T.cut_stable o) st (sourceCuspEquiv_labels W0 g n st)
    h11 h20 (T.cut_connected o) (T.cut_euler o) M R j fN hfN q hq
  have hSum : originalMixedExteriorRankSum A hcA W0 st r M W R j fN q =
      fun X => ∑ o : T.Orbit g n r,A₀ o X := by
    funext X
    exact WP.V5.OuterSigned.actual_window_catalogue_partition A T hcA X (β X)
      (fun σ => mixedWindowSum (A.model g n X) (hcA g n X) (SB.regularity g n st X)
        (chosenSourceLift (A.model g n X).surface) (β X) M R j fN q σ)
  have hMeas (o : T.Orbit g n r) : Measurable (A₀ o) := (hLaw o).1
  refine ⟨hSum ▸ Finset.measurable_sum _ (fun o _ => hMeas o),?_⟩
  have hMass : 0 < cuspVolume G g n := actual_cusp_volume_positive P G g n st hn₁
  have hμ : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ st (by simp))).symm
  have hMeasure (o : T.Orbit g n r) : Measurable (fun x => B₀ o x*res x) := (hLaw o).2.1.mul hres
  have hInt : (∫⁻X, originalMixedExteriorRankSum A hcA W0 st r M W R j fN q X
        ∂G.wpMeasure g n (fun _=>0)) =
      ∫⁻x, (∑o : T.Orbit g n r,T.coefficient o*B₀ o x)*res x ∂ν := by
    rw [hSum,lintegral_finsetSum _ (fun o _ => hMeas o)]
    simp only [Finset.sum_mul,mul_assoc]
    rw [lintegral_finsetSum _ (fun o _ => (hMeasure o).const_mul _)]
    apply Finset.sum_congr rfl
    intro o _
    rw [lintegral_const_mul _ (hMeasure o)]
    exact (hLaw o).2.2
  have hInner (x : PositiveLengths r) (hx : x ∈ physicalBox r W) :
      (∑ o : T.Orbit g n r,T.coefficient o*B₀ o x) ≤
        ENNReal.ofReal (U*K*J*(D*(g:ℝ)*cuspVolume G g n)) := by
    let mass (o : T.Orbit g n r) :=
      (mixedCutMultiplicity (T.cut o) M : ℝ)*(T.cut o).volumeProduct G x.val
    have hM (o : T.Orbit g n r) : 0 ≤ mass o := mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))
    have hNum := (div_le_iff₀ hMass).mp (hm x.val (fun e => ⟨(x.property e).le,hx e⟩))
    calc
      _ ≤ ∑o : T.Orbit g n r, ENNReal.ofReal (U*K*J)*ENNReal.ofReal (mass o) := by
        apply Finset.sum_le_sum
        intro o _
        refine ((mul_le_mul' (cut_orbit_coefficient_le_one T o) le_rfl).trans_eq (one_mul _)).trans ?_
        have hB := hSlice (T.cut o) (T.cut_stable o) x hx f q K J hK hJ hf hqJ
        simpa only [mass,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc] using hB
      _ = ENNReal.ofReal (U*K*J)*ENNReal.ofReal (∑o : T.Orbit g n r,mass o) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hM i),Finset.mul_sum]
      _ ≤ _ := by
        exact (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hNum)).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm
  have hJaco (x : PositiveLengths r) (hx : x ∈ physicalBox r W) :
      res x ≤ ENNReal.ofReal (W^r) := by
    calc
      _ ≤ ∏ _ : Fin r,ENNReal.ofReal W :=
        Finset.prod_le_prod (fun e _ => ENNReal.ofReal_le_ofReal (hx e))
      _ = _ := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow hW]
  have hBoundMean : (∫⁻x, (∑o : T.Orbit g n r,T.coefficient o*B₀ o x)*res x ∂ν) ≤
      ENNReal.ofReal (C*K*J*(g:ℝ)*cuspVolume G g n) := by
    calc
      _ ≤ ∫⁻_ : PositiveLengths r, ENNReal.ofReal (U*K*J*(D*(g:ℝ)*cuspVolume G g n)*W^r) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (positive_lengths_box_measurable r W)] with x hx
        exact (mul_le_mul' (hInner x hx) (hJaco x hx)).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = _ := by
        rw [lintegral_const,← ENNReal.ofReal_toReal hν,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [C,V]
        ring
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hInt,hμ,← ENNReal.ofReal_inv_of_pos hMass]
  refine (mul_le_mul' le_rfl hBoundMean).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  rfl

end WP.V5.Stage1.MixedCarrierWaist
