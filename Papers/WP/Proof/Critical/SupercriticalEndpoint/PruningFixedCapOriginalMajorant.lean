import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarCensus
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarTerm

/-! The original Q.7 sum over distinct physical outer waists is bounded
by the original labelled WP census, and its expectation is bounded by
the same original unweighted cap count times the length cutoff. -/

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
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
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

theorem original_pruning_attachment_has_wp_count_majorant
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ} (hg : 3 ≤ g) (d : ℝ), d ≤ 1 →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
        (hs : Stable g n), SourceLabelsAgree A AC.complete_domain β W hs →
      ∃ Q : G.Moduli g n (fun _ => 0) → ℝ≥0∞,
        Measurable Q ∧
        (∫⁻ X, Q X ∂wpProbability G g n) ≤ ENNReal.ofReal (C*d) *
          ∫⁻ X, (∑ a : ActualCapStar n,
            trueShapeLengthSum A AC.complete_domain β (actualCapStarData g a) d (fun _ => 1) X)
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
          (∑ i : Fin r, ∑ j ∈ D.internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
            (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤ Q X := by
  obtain ⟨C,hC,hCensus⟩ := original_fixed_cap_attachment_star_census_mean_le_uniform N I hCap
  refine ⟨C,hC,?_⟩
  intro g n hg d hd β hs hβ
  obtain ⟨hCapStable,f,hfConj,F,hF,hRead,hMeas,hMean⟩ := hCensus hg d hd β hs hβ
  let D (a : ActualCapStar n) := actualCapStarData g a
  let st (a : ActualCapStar n) := actualCapStarStable g (by omega) a
  let Ψ (a : ActualCapStar n) := cutIntrinsicNumericTest W N.slices (D a) (st a) (f a) (hfConj a) cap
  let Q (X : G.Moduli g n (fun _ => 0)) := ∑ a, trueShapeSum A AC.complete_domain β (D a)
    d W N.slices (st a) (F a) (Ψ a) X
  refine ⟨Q,hMeas,hMean,?_⟩
  intro X hAgree r o κ ho B hc l E K p hp hY U hSide hGenus root hRoot hSmall b hb hsmall hπ hdb hlen mass
  let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let dOut (i : Fin r) := (E.cuspSet (U i)).card
  let Weight (i : Fin r) := ∑ j ∈ E.internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
    (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)
  let Records := Σ a : ActualCapStar n, Window B 1 d
  let Raw (a : Records) : ℝ≥0∞ :=
    if h : Nonempty (MulticurveCutData.Isomorphism (descriptor B hc l (β X) a.2) (D a.1))
    then Ψ a.1 (decode A AC.complete_domain β (D a.1) d W N.slices (st a.1) (F a.1) ⟨X,a.2,h⟩)
    else 0
  have hTerm (i : Fin r) :
      ∃ a : Records, a.2.val 0 = A.primitiveEquiv g n X (κ i) ∧ Weight i ≤ Raw a := by
    let k := dOut i
    have hk : 2 ≤ k := by
      have hB := planar_side_vertex_budget E (T.cut_stable o) i (U i) (hSide i) (hGenus i)
      have hN := Finset.card_pos.mpr (hSide i).1
      change 2 ≤ (E.cuspSet (U i)).card
      omega
    have hkn : k ≤ n := by
      dsimp only [k,dOut]
      simpa only [Fintype.card_fin] using (Finset.card_le_univ (E.cuspSet (U i)))
    obtain ⟨σ,v,hWaist,hImage,q,a,hAll⟩ := exists_original_pruning_cap_labelled_star A T AC Cuts
      o X κ ho β W N.slices hs (by omega) d hAgree p hp hY i (hlen i) (U i) (hSide i) (hGenus i) (hSmall i)
    let q' : ActualCapStar n := ⟨⟨k,Finset.mem_Icc.mpr ⟨hk,hkn⟩⟩,q⟩
    let record : Records := ⟨q',σ⟩
    refine ⟨record,hWaist,?_⟩
    change Weight i ≤ if h : Nonempty (MulticurveCutData.Isomorphism
      (descriptor B hc l (β X) σ) (D q')) then Ψ q' (decode A AC.complete_domain β (D q') d W
        N.slices (st q') (F q') ⟨X,σ,h⟩) else 0
    rw [dite_eq_left ⟨a⟩]
    exact original_trimmed_attachment_le_labelled_wp_star_term A T AC Cuts o X κ ho N (by omega)
      p hp hY U hSide hGenus root hRoot i d b hb hsmall hπ hdb hlen β σ v hWaist hImage q hk
      a hAll (hCapStable q') (F q') (hF q') (f q') (hfConj q') (hRead q')
  choose a hWaist hWeight using hTerm
  have hInj : Function.Injective a := by
    intro i j hij
    have hRead : (a i).2.val 0 = (a j).2.val 0 :=
      congrArg (fun t : Records => t.2.val 0) hij
    exact T.orbit_injective o X κ ho
      ((A.primitiveEquiv g n X).injective ((hWaist i).symm.trans (hRead.trans (hWaist j))))
  change (∑ i, Weight i) ≤ Q X
  calc
    _ ≤ ∑ i, Raw (a i) := Finset.sum_le_sum (fun i _ => hWeight i)
    _ ≤ ∑' e : Records, Raw e := by
      simpa only [tsum_fintype] using ENNReal.tsum_comp_le_tsum_of_injective hInj Raw
    _ = _ := by
      rw [ENNReal.tsum_sigma',tsum_fintype]
      rfl

end WP.V5.Stage1.PruningAttachment
