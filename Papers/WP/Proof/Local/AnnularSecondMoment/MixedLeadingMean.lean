import Papers.WP.Proof.Local.AnnularSecondMoment.MixedPhysicalPartition

/-! The genuine leading mixed geometric sum, compared in expectation to
the full physical product using its measurable error majorant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.NativeRootBudget WP.V5.OuterSigned WP.V5.RawFibre
open WP.V5.AnnularMean WP.V5.Local.AnnularVariance

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

def originalPhysicalMixedLeadingExteriorSum {g n : ℕ} (hs : WP.Stable g n)
    (R L : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  physicalMixedLeadingExteriorSum B (hcA g n X) (SB.regularity g n hs X) l
    (sourceCuspEquiv W0 g n hs X) (FinitePrimitive.originalSupportingPieces B (hcA g n X) l) R L j f q

include T S0 in
/-- The leading original marked-waist stratum has the complete mixed
positive moment up to the three original remainders of weight O(g).
The uniform comparison uses the actual WP law and requires no stipulated
measurability of a physical carrier selector. -/
theorem original_physical_mixed_leading_mean_squeeze
    (R S : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K J : ℝ),
        0 ≤ K → 0 ≤ J → (∀ x, |f.val x| ≤ K) → (∀ x, |q.val x| ≤ J) →
        let fN := fun a => ENNReal.ofReal (extendWindowTest f.val a)
        let qN := fun L => ENNReal.ofReal |annularWeight S k q.val L|
        let μ := wpProbability G (gs m) (ns m)
        let L := ∫⁻ X, originalPhysicalMixedLeadingExteriorSum A hcA W0 (hst m) R S j fN qN X ∂μ
        let P := ∫⁻ X, sourceNN (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
          (SB.regularity (gs m) (ns m) (hst m) X) R j fN *
          actualSimpleSum (A.model (gs m) (ns m) X) S qN ∂μ
        L ≤ P ∧ P ≤ L + ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨N,hN⟩ := uniform_physical_interior_waist_count.{u,w} R S hR j
  obtain ⟨D,hD,hWeight⟩ := actual_annular_weight_uniform_bound S
  obtain ⟨C,hC,hExterior⟩ := original_physical_exterior_nonleading_pair_majorant A T hcA W0 S0
    R S hR j hj gs ns hst hg lam hlam hd
  let J0 := rootCap R j+2+N
  let Z m (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
      (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    originalPhysicalMixedBoundaryWaistSum A hcA (SB:=SB) (hst m) R S j f q X +
    originalPhysicalMixedInteriorWaistSum A hcA (SB:=SB) (hst m) R S j f q X
  have hZ : ∀ m f, Measurable f → ∀ q J, (∀ L, q L ≤ J) →
      ∀ X : G.Moduli (gs m) (ns m) (fun _ => 0),
        Z m f q X ≤ (J0 : ℝ≥0∞)*J*
          sourceNN (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
            (SB.regularity (gs m) (ns m) (hst m) X) R j f := by
    intro m f hf q J hJ X
    let B := A.model (gs m) (ns m) X
    let l := chosenSourceLift B.surface
    let SP := FinitePrimitive.originalSupportingPieces B (hcA (gs m) (ns m) X) l
    let reg := SB.regularity (gs m) (ns m) (hst m) X
    have hb := physical_boundary_waist_sum_le_source B (hcA (gs m) (ns m) X) reg l
      (sourceCuspEquiv W0 _ _ (hst m) X) SP R S hR j hj f hf q J hJ
    have hi := physical_mixed_interior_waist_le_source B (hcA (gs m) (ns m) X) reg SP R S j hj
      f hf q J hJ N (hN B (hcA (gs m) (ns m) X) reg SP f)
    refine (add_le_add hb hi).trans_eq ?_
    rw [←add_mul,←add_mul,←Nat.cast_add]
  obtain ⟨E,hE,hCollision⟩ := original_mixed_wp_pointwise_rate A hcA (SB:=SB)
    R S hR j k hk gs ns hst hg lam hlam hd J0 Z hZ
  refine ⟨C*D+E,add_nonneg (mul_nonneg hC hD.le) hE,?_⟩
  filter_upwards [hExterior,hCollision] with m hm hzm
  intro f q K J hK hJ hf hq fN qN μ L P
  have hfN : Measurable fN := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hqN : Measurable qN := (measurable_annularWeight S k hk q.val q.property.1 J hq).abs.ennreal_ofReal
  have hqB (l : ℝ) : qN l ≤ ENNReal.ofReal (D*J) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [max_eq_left hJ] using hWeight k hk q.val q.property.1 J hq l
  obtain ⟨B0,hB0,hBPoint,hBMean⟩ := hm f qN hqN K (D*J) hK (mul_nonneg hD.le hJ) hf hqB
  let leading (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    originalPhysicalMixedLeadingExteriorSum A hcA W0 (hst m) R S j fN qN X
  let total (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    sourceNN (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
      (SB.regularity (gs m) (ns m) (hst m) X) R j fN *
      actualSimpleSum (A.model (gs m) (ns m) X) S qN
  have hS (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    physical_mixed_leading_squeeze (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
      (SB.regularity (gs m) (ns m) (hst m) X) (chosenSourceLift (A.model (gs m) (ns m) X).surface)
      (sourceCuspEquiv W0 _ _ (hst m) X)
      (FinitePrimitive.originalSupportingPieces _ (hcA (gs m) (ns m) X)
        (chosenSourceLift (A.model (gs m) (ns m) X).surface)) R S j hj fN hfN qN
  refine ⟨lintegral_mono (fun X => (hS X).1),?_⟩
  let e := ENNReal.ofReal (E*K*J*(gs m:ℝ))
  change (∫⁻ X, total X ∂μ) ≤ (∫⁻ X, leading X ∂μ) + _
  calc
    _ ≤ ∫⁻ X, (leading X + B0 X) + e ∂μ := by
      apply lintegral_mono
      intro X
      have hh := add_le_add (add_le_add_right (hBPoint X) (leading X))
        (hzm f q K J hK hJ hf hq X)
      have he := (hS X).2
      change total X ≤ leading X + originalPhysicalExteriorNonleadingSum A hcA W0 (hst m)
        R S j fN qN X + originalPhysicalMixedBoundaryWaistSum A hcA (SB:=SB) (hst m) R S j fN qN X +
          originalPhysicalMixedInteriorWaistSum A hcA (SB:=SB) (hst m) R S j fN qN X at he
      rw [add_assoc (leading X + _) _ _] at he
      exact he.trans (by simpa only [Z,e] using hh)
    _ = (∫⁻ X, leading X ∂μ) + (∫⁻ X, B0 X ∂μ) + e * μ univ := by
      rw [lintegral_add_right _ measurable_const,lintegral_add_right _ hB0,lintegral_const]
    _ ≤ (∫⁻ X, leading X ∂μ) + ENNReal.ofReal (C*K*(D*J)*(gs m:ℝ)) + e := by
      have hmμ : μ univ ≤ 1 := by
        by_cases hMass : G.wpMeasure (gs m) (ns m) (fun _ => 0) univ = 0
        · simp [μ,wpProbability,Measure.smul_apply,hMass]
        · let _ : IsProbabilityMeasure μ := wpProbability_isProbabilityMeasure G (gs m) (ns m) (hst m) hMass
          rw [measure_univ]
      have hEm : e * μ univ ≤ e := (mul_le_mul' le_rfl hmμ).trans_eq (mul_one e)
      exact add_le_add (add_le_add_right hBMean _) hEm
    _ = _ := by
      rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring

end WP.V5.Stage1.MixedCarrierWaist
