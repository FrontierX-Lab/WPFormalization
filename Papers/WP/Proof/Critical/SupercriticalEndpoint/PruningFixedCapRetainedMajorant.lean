import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapWeightedCensus
import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Eligibility
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarTerm

/-! The retained-leaf part of Q.7 keeps both the physical conductance
and the score test in the exact original WP disintegration. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.LogCuspBudget
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)

local notation "cap" => Fin.succ (0 : Fin 1)

/-- The physical conductance is bounded by this finite Borel weight
on every retained outer cuff of the given cusp count. -/
def retainedOuterAttachmentWeight (τ : ℝ) (k : ℕ) (L : ℝ) : ℝ≥0∞ :=
  if L ≤ physicalP * τ * ((k : ℝ) - 1) then ENNReal.ofReal (L / Real.pi * 2) else 0

theorem measurable_retainedOuterAttachmentWeight (τ : ℝ) (k : ℕ) :
    Measurable (retainedOuterAttachmentWeight τ k) := by
  change Measurable ((Iic (physicalP * τ * ((k : ℝ) - 1))).indicator
    (fun L : ℝ => ENNReal.ofReal (L / Real.pi * 2)))
  exact ((measurable_id.div_const Real.pi).mul_const 2).ennreal_ofReal.indicator measurableSet_Iic

theorem retainedOuterAttachmentWeight_ne_top (τ : ℝ) (k : ℕ) (L : ℝ) :
    retainedOuterAttachmentWeight τ k L ≠ ⊤ := by
  unfold retainedOuterAttachmentWeight
  split <;> simp

theorem original_retained_leaf_has_wp_weight_majorant
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ} (hg : 3 ≤ g) (d τ : ℝ), d ≤ 1 →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
        (hs : Stable g n), SourceLabelsAgree A AC.complete_domain β W hs →
      ∃ Q : G.Moduli g n (fun _ => 0) → ℝ≥0∞,
        Measurable Q ∧
        (∫⁻ X, Q X ∂wpProbability G g n) ≤ ENNReal.ofReal (C*d) *
          ∫⁻ X, (∑ a : ActualCapStar n,
            trueShapeLengthSum A AC.complete_domain β (actualCapStarData g a) d
              (fun x => retainedOuterAttachmentWeight τ a.1.val (x 0)) X)
            ∂wpProbability G g n ∧
        ∀ (X : G.Moduli g n (fun _ => 0))
          (hAgree : PhysicalShortWaistTypeAgreement A T AC X (β X) d)
          {r : ℕ} (o : T.Orbit g n r) (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ),
          let B := A.model g n X
          let hc := AC.complete_domain g n X
          let l := chosenSourceLift (BorderedGeometry.surface B)
          letI hDisc : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
          letI hFree : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
          let D := T.cut o
          let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
          ∀ (p : Fin D.components → ℍ) (_ : ∀ c, p c ∈ cutOpen l.group F)
            (_ : ∀ c, sourceImage B hc l F (p c) =
              ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
            (U : Fin r → Finset (Fin D.components))
            (_ : ∀ i, D.IsSide i (U i)) (_ : ∀ i, D.SideGenus (U i) 0)
            (root : Fin D.components) (_ : ∀ i, root ∉ U i)
            (_ : ∀ i, 2 * (D.cuspSet (U i)).card < 2*g+n)
            (b : ℝ), 0 ≤ b → b ≤ (2 * Real.exp 1)⁻¹ → b ≤ Real.pi / 6 →
              d ≤ b / 4 → (∀ i, H.length (κ i) ≤ d) →
          let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) (actualTrimmedAmbient l.group F b)
          let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
          let c (e : Fin r) := conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
          (∑ i ∈ E, ENNReal.ofReal (c i) * ∑ j ∈ D.internalEdges (U i),
            ENNReal.ofReal ((mass j / mass i)^2 * (c j)⁻¹)) ≤ Q X := by
  obtain ⟨C,hC,hCensus⟩ := original_fixed_cap_attachment_weighted_census_mean_le_uniform N I hCap
  refine ⟨C,hC,?_⟩
  intro g n hg d τ hd β hs hβ
  obtain ⟨hCapStable,f,hfConj,F,hF,hRead,hWeighted⟩ := hCensus hg d hd β hs hβ
  obtain ⟨hMeas,hMean⟩ := hWeighted (retainedOuterAttachmentWeight τ)
    (measurable_retainedOuterAttachmentWeight τ) (retainedOuterAttachmentWeight_ne_top τ)
  let D (a : ActualCapStar n) := actualCapStarData g a
  let st (a : ActualCapStar n) := actualCapStarStable g (by omega) a
  let Ψ (a : ActualCapStar n) := cutIntrinsicNumericTest W N.slices (D a) (st a) (f a) (hfConj a) cap
  let Q (X : G.Moduli g n (fun _ => 0)) := ∑ a, trueShapeSum A AC.complete_domain β (D a)
    d W N.slices (st a) (F a) (fun t => retainedOuterAttachmentWeight τ a.1.val (t.1.val 0) * Ψ a t) X
  refine ⟨Q,hMeas,hMean,?_⟩
  intro X hAgree r o κ ho B hc l E K p hp hY U hSide hGenus root hRoot hSmall b hb hsmall hπ hdb hlen mass R conduct
  let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let dOut (i : Fin r) := (E.cuspSet (U i)).card
  let Weight (i : Fin r) := ∑ j ∈ E.internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
    (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)
  let Records := Σ a : ActualCapStar n, Window B 1 d
  let Raw (a : Records) : ℝ≥0∞ :=
    if h : Nonempty (MulticurveCutData.Isomorphism (descriptor B hc l (β X) a.2) (D a.1))
    then
      let t := decode A AC.complete_domain β (D a.1) d W N.slices (st a.1) (F a.1) ⟨X,a.2,h⟩
      retainedOuterAttachmentWeight τ a.1.1.val (t.1.val 0) * Ψ a.1 t
    else 0
  have hTerm (i : ↥R) :
      ∃ a : Records, a.2.val 0 = A.primitiveEquiv g n X (κ i.val) ∧
        ENNReal.ofReal (conduct i.val) * Weight i.val ≤ Raw a := by
    let e := i.val
    let k := dOut e
    have hk : 2 ≤ k := by
      have hB := planar_side_vertex_budget E (T.cut_stable o) e (U e) (hSide e) (hGenus e)
      have hN := Finset.card_pos.mpr (hSide e).1
      change 2 ≤ (E.cuspSet (U e)).card
      omega
    have hkn : k ≤ n := by
      dsimp only [k,dOut]
      simpa only [Fintype.card_fin] using (Finset.card_le_univ (E.cuspSet (U e)))
    obtain ⟨σ,v,hWaist,hImage,q,a,hAll⟩ := exists_original_pruning_cap_labelled_star A T AC Cuts
      o X κ ho β W N.slices hs (by omega) d hAgree p hp hY e (hlen e) (U e) (hSide e) (hGenus e) (hSmall e)
    let q' : ActualCapStar n := ⟨⟨k,Finset.mem_Icc.mpr ⟨hk,hkn⟩⟩,q⟩
    let record : Records := ⟨q',σ⟩
    refine ⟨record,hWaist,?_⟩
    let t := decode A AC.complete_domain β (D q') d W N.slices (st q') (F q') ⟨X,σ,⟨a⟩⟩
    have hRaw : Raw record = retainedOuterAttachmentWeight τ k (t.1.val 0) * Ψ q' t := by
      dsimp only [Raw,record]
      rw [dite_eq_left ⟨a⟩]
    have hL : t.1.val 0 = H.length (κ e) := by
      change B.curves.length (σ.val 0) = _
      rw [hWaist,A.length_eq]
    have hMassCap := nativeSideMass_le A T AC Cuts o X κ ho l p hp hY e (U e)
      (hSide e) (hGenus e) (actualTrimmedAmbient l.group K b)
    have hMem : e ∈ retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group K b) b τ :=
      i.property
    have hPositive : 0 < mass e ∧ conduct e / mass e ≤ τ := (Finset.mem_filter.mp hMem).2
    have hEligible : H.length (κ e) ≤ physicalP * τ * ((k : ℝ) - 1) :=
      physical_retained_waist_bound _ d b _ τ _ (H.length_pos _) (hlen e) hdb hPositive.1
        hMassCap hPositive.2
    have hNumerator : ENNReal.ofReal (conduct e) ≤ retainedOuterAttachmentWeight τ k (t.1.val 0) := by
      rw [hL,retainedOuterAttachmentWeight,ite_eq_left hEligible]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨_,hCupper⟩ := actual_trimming_conductance_error (H.length (κ e)) d b
        (H.length_pos _) (hlen e) hdb
      have hbPos : 0 < b := by linarith [H.length_pos (κ e), hlen e]
      have hδ : 1 + 4 * d / b ≤ 2 := by
        have h := (div_le_one hbPos).mpr (show 4 * d ≤ b by linarith)
        linarith
      exact hCupper.trans (mul_le_mul_of_nonneg_left hδ (div_nonneg (H.length_pos _).le Real.pi_pos.le))
    have hReadCut : Weight e ≤ Ψ q' t := by
      exact original_trimmed_attachment_le_labelled_wp_star_term A T AC Cuts o X κ ho N (by omega)
        p hp hY U hSide hGenus root hRoot e d b hb hsmall hπ hdb hlen β σ v hWaist hImage q hk
        a hAll (hCapStable q') (F q') (hF q') (f q') (hfConj q') (hRead q')
    rw [hRaw]
    exact mul_le_mul' hNumerator hReadCut
  choose a hWaist hWeight using hTerm
  have hInj : Function.Injective a := by
    intro i j hij
    have hRead : (a i).2.val 0 = (a j).2.val 0 :=
      congrArg (fun t : Records => t.2.val 0) hij
    exact Subtype.ext (T.orbit_injective o X κ ho
      ((A.primitiveEquiv g n X).injective ((hWaist i).symm.trans (hRead.trans (hWaist j)))))
  change (∑ i ∈ R, ENNReal.ofReal (conduct i) * Weight i) ≤ Q X
  calc
    _ = ∑ i : ↥R, ENNReal.ofReal (conduct i.val) * Weight i.val :=
      (Finset.sum_coe_sort R _).symm
    _ ≤ ∑ i : ↥R, Raw (a i) := Finset.sum_le_sum (fun i _ => hWeight i)
    _ ≤ ∑' e : Records, Raw e := by
      simpa only [tsum_fintype] using ENNReal.tsum_comp_le_tsum_of_injective hInj Raw
    _ = _ := by
      rw [ENNReal.tsum_sigma',tsum_fintype]
      rfl

end WP.V5.Stage1.PruningAttachment
