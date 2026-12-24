import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapReferenceTopology
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentOriginal
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapUntrimmedMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapMaskedMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapJointMoment
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapLabelledMoment
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOuterMoment
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapRetainedLeafMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapRetainedLeafProbability
import Papers.WP.Proof.Local.ActualClosedPlanarCapping
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositivePlanarOrbitIntegration

/-! The exact positive-boundary estimates with the planar integration and
capping inputs discharged on the very same WP source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Classical BigOperators Topology

namespace WP.V5.Stage1.PruningAttachment
universe u v w z s
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.FermiCollar WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.GenuineChildCut
open WP.Critical WP.RandomGeometry WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.RandomGeometry.PlanarCut WP.External.ShortActualCutRealizationGeometry
open WP.V5.PreassignedCut WP.V5.EndpointCuts WP.V5.Local.CoreSL WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.LogCuspBudget
open WP.V5.DenseGeometry WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut ConvexDomain GlobalFactory WP.Geometry.HyperbolicCusps
open WP.V5.SourceCuspLabels WP.V5.Stage1.PruningRetainedStarComparison
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.RawFibre WP.V5.DenseScales

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  {M : HuangBorderedModuliFamily.{u, v, w} G}
  (N : ClassicalBorderedWPSource W M) (a l : ℕ) (hs : Stable 0 (a + l + 1))
local notation "k" => a + l

include N in
theorem proved_fixed_positive_cap_away_cutoff_wp
    (ha : 1 ≤ a) (hl : 2 ≤ l) (L : ℝ) (hL : 0 < L)
    (d : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let x : Fin 1 → ℝ := fun _ => L
    let L₀ := carrierBoundaryLengths k x
    let μ := G.wpMeasure 0 (a + l + 1) L₀
    let test (X : G.Moduli 0 (a + l + 1) L₀) :=
      let Y := M.realize 0 k 1 hs x (fun _ => hL) X
      let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
      ∑ γ ∈ Y.model.curves.short d,
        if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
          (Y.model.surface.area ((Y.model.curves.trace γ)ᶜ \
            connectedComponentIn (Y.model.curves.trace γ)ᶜ root)).toReal =
              2 * Real.pi * ((l : ℝ)-1)
        then F (Y.model.curves.length γ) else 0
    Measurable test ∧ (∫⁻ X, test X ∂(μ univ)⁻¹ • μ) =
      ∫⁻ t in Ioc 0 d, F t * ENNReal.ofReal (planarCapWPAllocationRatio G a l L t * t) := by
  exact original_fixed_positive_cap_away_cutoff_wp N a l hs
    (actual_fixed_positive_planar_orbit_integration W N.slices a l hs)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping ha hl L hL d F hF

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  {M : HuangBorderedModuliFamily.{u, v, w} G}

theorem proved_fixed_positive_cap_attachment_majorant_mean_le
    (N : ClassicalBorderedWPSource W M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k + 1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 →
      let μ := G.wpMeasure 0 (k + 1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
      Measurable (nativeFixedCapAttachmentMajorant M k hs L hL d) ∧
        (∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L hL d X ∂(μ univ)⁻¹ • μ) ≤
          ENNReal.ofReal (C*d) := by
  exact original_fixed_positive_cap_attachment_majorant_mean_le N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W : ClassicalWPSource B₀}
  {M : HuangBorderedModuliFamily.{u, v, w} G}

theorem proved_fixed_positive_cap_untrimmed_attachment_mean_le
    (N : ClassicalBorderedWPSource W M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k + 1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 → ∀ b : ℝ, d < b →
      let μ := G.wpMeasure 0 (k + 1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
      let F X := nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X univ
      Measurable F ∧ (∫⁻ X, F X ∂(μ univ)⁻¹ • μ) ≤ ENNReal.ofReal (C * d) := by
  exact original_fixed_positive_cap_untrimmed_attachment_mean_le N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W : ClassicalWPSource B₀}
  {M : HuangBorderedModuliFamily.{u, v, w} G}

theorem proved_fixed_positive_cap_masked_attachment_mean_le
    (N : ClassicalBorderedWPSource W M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (_hk : 2 ≤ k) (hs : Stable 0 (k + 1))
      (l₀ : SL2Lift (Deck (W.typeData 0 (k + 1) hs).reference.val))
      [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
      (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l₀.group univ ≠ ⊤)
      (_hg : geometricGenus l₀.group hf = 0)
      (L : ℝ) (hL : 0 < L) (d : ℝ) (_hLd : L ≤ d) (_hd : d ≤ 1)
      (b : ℝ) (_hdb : d < b),
      let x : Fin 1 → ℝ := fun _ => L
      let μ := G.wpMeasure 0 (k + 1) (carrierBoundaryLengths k x)
      let Y (X : G.Moduli 0 (k + 1) (carrierBoundaryLengths k x)) :=
        M.realize 0 k 1 hs x (fun _ => hL) X
      ∀ (K : ∀ X, Set (Y X).model.surface.Point),
        (∀ X, Real.pi * ((k : ℝ) - 1) ≤ ((Y X).model.surface.area (K X)).toReal) →
        (∫⁻ X, nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X (K X) ∂(μ univ)⁻¹ • μ) ≤
          ENNReal.ofReal (C*d) := by
  exact actual_fixed_positive_cap_masked_attachment_mean_le N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u, v, w} G}

theorem proved_measurable_original_fixed_cap_attachment_moment
    (N : ClassicalBorderedWPSource W M)
    (k : ℕ) (hs : Stable 0 (k + 1)) (d : ℝ)
    (J : JointBorderedTypeSource (N.slices.typeSource 0 (k + 1) hs) (oneWaistFace k)) :
    Measurable (fun L : Ioi (0 : ℝ) =>
      ∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L.val L.property d X
        ∂G.wpMeasure 0 (k + 1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val))) := by
  exact measurable_original_fixed_cap_attachment_moment N
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping k hs d J

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u, v, w} G}

theorem proved_fixed_cap_labelled_product_attachment_moment_le
    (N : ClassicalBorderedWPSource W M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k + 1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 → ∀ (σ : Equiv.Perm (Fin (k + 1))),
      let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
      let hV := carrier_lengths_nonnegative k (fun _ : Fin 1 => L) (fun _ => hL)
      let ref := (W.typeData 0 (k + 1) hs).referencePeripheral
      let μ := G.wpMeasure 0 (k + 1) V
      let μ' := G.wpMeasure 0 (k + 1) (V ∘ σ)
      ∃ e : G.Moduli 0 (k + 1) V ≃ᵐ G.Moduli 0 (k + 1) (V ∘ σ),
        MeasurePreserving e μ μ' ∧
        (∀ (Q : QuotientSurface.{0}) (ρ : MarkedRepresentation ref V),
          CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ) →
          ∃ τ : MarkedRepresentation ref (V ∘ σ),
            ∃ _ : CoreCoordinateRealization Q (markedImage τ),
              (N.slices.typeSource 0 (k + 1) hs).toOriginal _ (fun i => hV (σ i)) (toModuli τ) =
                e ((N.slices.typeSource 0 (k + 1) hs).toOriginal _ hV (toModuli ρ))) ∧
        let F := nativeFixedCapAttachmentMajorant M k hs L hL d ∘ e.symm
        Measurable F ∧ ∀ {Z : Type s} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν],
          (∫⁻ p, F p.1 ∂μ'.prod ν) ≤ μ' univ * ν univ * ENNReal.ofReal (C*d) := by
  exact original_fixed_cap_labelled_product_attachment_moment_le N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u, v, w} G}

theorem proved_fixed_cuff_attachment_outer_moment_le
    (N : ClassicalBorderedWPSource W M)
    (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ}, 3 ≤ g → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
      ∀ (hs : Stable 0 (k + 1)) (d : ℝ), d ≤ 1 →
      ∀ (φ : ℝ → ℝ≥0∞), Measurable φ →
      let I := Ioc (0 : ℝ) d
      (∫⁻ L : I,
        let μ := G.wpMeasure 0 (k + 1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val))
        let F := nativeFixedCapAttachmentMajorant M k hs L.val L.property.1 d
        (φ L.val * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L.val * L.val)) *
          (∫⁻ X, F X ∂(μ univ)⁻¹ • μ)
        ∂(volume : Measure ℝ).comap Subtype.val) ≤
        ENNReal.ofReal (C*d) * ∫⁻ X, typeSum H X k d φ ∂wpProbability G g n := by
  exact original_fixed_cuff_attachment_outer_moment_le N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping T MI

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u, v, w} G} (N : ClassicalBorderedWPSource W M)

include MI N in
theorem proved_retained_leaf_fixed_cuff_mean_le_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop,
      ∀ (d τ : ℝ), 0 ≤ d → d ≤ 1 → 0 ≤ τ →
      let n := n g
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W g n X).group)
        (hs : Stable g n),
        SourceLabelsAgreeAtLift A AC.complete_domain W (chosenAmbientWPLift W g n) β hs →
      ∃ Q : G.Moduli g n (fun _ => 0) → ℝ≥0∞,
        Measurable Q ∧
        (∫⁻ X, Q X ∂wpProbability G g n) ≤
          ENNReal.ofReal (C * (n : ℝ) * d * τ^3 * (denseEpsilon g n) ^ (-(3/2) : ℝ)) ∧
        ∀ (X : G.Moduli g n (fun _ => 0))
          (_hAgree : PhysicalShortWaistTypeAgreementAtLift A T AC X (chosenAmbientWPLift W g n X)
            (β X) d)
          {r : ℕ} (o : T.Orbit g n r) (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ),
          let B := A.model g n X
          let hc := AC.complete_domain g n X
          let l := chosenAmbientWPLift W g n X
          letI _hDisc : DiscreteTopology l.group := source_lift_discrete B.surface l
          letI _hFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
          let D := T.cut o
          let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
          ∀ (p : Fin D.components → ℍ) (_ : ∀ c, p c ∈ cutOpen l.group F)
            (_ : ∀ c, sourceImage B hc l F (p c) =
              ((Cuts.cut o X κ ho).piece c).point ''
                intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
            (U : Fin r → Finset (Fin D.components))
            (_ : ∀ i, D.IsSide i (U i)) (_ : ∀ i, D.SideGenus (U i) 0)
            (root : Fin D.components) (_ : ∀ i, root ∉ U i)
            (_ : ∀ i, 2 * (D.cuspSet (U i)).card < 2*g+n)
            (b : ℝ), 0 ≤ b → b ≤ (2 * Real.exp 1)⁻¹ → b ≤ Real.pi / 6 →
              d ≤ b / 4 → (∀ i, H.length (κ i) ≤ d) →
          let mass (j : Fin r) :=
            nativeSideMass A T AC o X κ l p (U j) (actualTrimmedAmbient l.group F b)
          let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
          let c (e : Fin r) :=
            conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
          (∑ i ∈ E, ENNReal.ofReal (c i) * ∑ j ∈ D.internalEdges (U i),
            ENNReal.ofReal ((mass j / mass i)^2 * (c j)⁻¹)) ≤ Q X := by
  exact original_retained_leaf_fixed_cuff_mean_le_uniform A T AC Cuts MI N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping

end

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u, v, w} G} (N : ClassicalBorderedWPSource W M)

include MI N in
theorem proved_retained_leaf_fixed_cuff_pruning_probability (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) :
    let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
    let d (g : ℕ) := qPruningLength (n g)
    let b (g : ℕ) := (Real.sqrt (L g))⁻¹
    let τ (g : ℕ) := L g ^ 2 / denseS P g (n g)
    let amp (g : ℕ) := 400 * (1 + d g / (b g * (a * (denseEpsilon g (n g) ^ 2 / L g ^ 4))))
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g,
        RetainedLeafWeightBound A T AC Cuts W (d g) (b g) (τ g) X
          (fun w => ENNReal.ofReal (amp g) * w < ENNReal.ofReal θ) := by
  exact original_retained_leaf_fixed_cuff_pruning_probability A T AC Cuts MI N
    (actual_fixed_positive_planar_orbit_integration W N.slices)
    WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping C n hn hw a θ ha hθ

end

end WP.V5.Stage1.PruningAttachment
