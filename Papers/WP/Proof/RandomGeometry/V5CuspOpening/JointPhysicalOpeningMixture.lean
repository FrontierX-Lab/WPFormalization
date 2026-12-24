import Papers.WP.Proof.RandomGeometry.ActualOpeningFold
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningDegreeOneDevelopment
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningPhysicalMixture

/-! The measurable map and the Sobolev cutoff live on the same
positive marked WP surface, now carrying the normalized opening mixture
for every stable sphere and every positive boundary length. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.CuspOpening

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology
open WP.V5.Brownian.BC
open WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.OpeningHead
open WP.External
open WP.External.HyperbolicPacking
open WP.V5.Local
open WP.V5.Local.WPSource
open WP.V5.Local.Joint
open WP.V5.Brownian
open WP.V5.Brownian.BC.CoefficientRoot
open WP.Geometry.HyperbolicModel
open WP.V5.Local.Representation
open WP.V5.Local.BorderedSource
open WP.V5.DenseGeometry
open WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.CoreMarking
open WP.V5.Local.BasedCarrier
open OpeningHead
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel.ConvexDomain
open SideDevelopment
open WP.V5.Brownian.BC.FiniteForestGeometry

set_option maxHeartbeats 6800000 in
-- Simultaneous unfolding of the finite dictionary and joint marked WP geometry.
/-- The physical joint degree-one coupling, including its raw angle law,
the exact probability mixture, the gluing and the energy estimate. -/
theorem joint_physical_opening_mixture_gluing_energy :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (N : ℕ) (hs : WP.Stable 0 (N + 2)) (L : ℝ) (hL : 0 < L),
      let B := B₀
      let W := (W₀).typeData 0 (N + 2) hs
      let F := actualFiniteWPNormalizedGeometrySource
      let D := actualFiniteWPDictionary W
      let J := (J₀).typeSource 0 (N + 2) hs
      let l := oneBoundaryLengths (N + 2) L
      let p := cuspVolume G₀ 0 (N + 2) / wpVolume G₀ 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → (G₀).Moduli 0 (N + 2) l,
      Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (decode (actualFiniteWPLabelledShapeCode i y))) ∧
      Measure.map (decode ∘ D.encode) ((G₀).wpMeasure 0 (N + 2) (fun _ => 0)) =
        labelledChartConstant N • Measure.sum (fun i : ActualFiniteWPLabelledShape N =>
          (actualFiniteWPStrictShapeCellMeasure i).map
            (decode ∘ actualFiniteWPLabelledShapeCode i)) ∧
      0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
      (∃ R : Measure ((G₀).Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G₀ (N + 2) L =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G₀ 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) ∧
      ∀ᵐ X ∂wpProbability (G₀) 0 (N + 2),
        ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
          let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
          let R := F.realize t
          let U := W.sourceCusps X
          let Δ := U.lift.group
          let _ := U.discrete
          let _ := U.free
          let ΓL := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L)
            (openingStrength_pos hL).le
          let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L)
            (openingStrength_pos hL).le
          let _ := native_free_of_torsionFree _ ΓL.property.2
          let _ := lift_discrete (Deck ΓL) l
          let _ := lift_free (Deck ΓL) l
          (∃ η : BorderedWP.MarkedRepresentation W.referencePeripheral
              (oneBoundaryLengths (N + 2) L),
            J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le) (BorderedWP.toModuli η) =
              decode (D.encode X) ∧ (BorderedWP.markedImage η).val.group = ΓL.val.group) ∧
          (∃ Q : SL(2,ℝ),
            (Deck (B.group 0 (N + 2) hs X)).map (MulAut.conj (QuotientGroup.mk Q :
              PSL2)).toMonoidHom =
              holonomyGroup R.geometry.atlas ∧
            (QuotientGroup.mk Q : PSL2) * (U.peripheral.generator 0 : PSL2) *
                (QuotientGroup.mk Q : PSL2)⁻¹ = (QuotientGroup.mk (openingMatrix 0) : PSL2)) ∧
          (∀ i : OpeningFoldIndex t.val,
            bmzDegreeOneDevelopedLeafPairing R.geometry.atlas.chart hL i =
              openingFoldGenerator R.geometry.atlas (openingStrength L) i) ∧
          (∀ (v w : Vertex (.inl t.val)) (i j : Fin 3) (r : ℝ),
            AdjacentSides (.inl t.val) v i w j →
            R.geometry.atlas.chart v • sidePoint i r =
              R.geometry.atlas.chart w • sidePoint j
                (vertexCentre (.inl t.val) v i + vertexCentre (.inl t.val) w j - r)) ∧
          openingPhysicalChamber R.geometry.atlas 0 =
            openingPhysicalChamber R.geometry.atlas (openingStrength L) ∩ {z | 0 ≤ z.re} ∧
          (openingPhysicalChamber R.geometry.atlas (openingStrength L) ∩
            CoreCover.coreDomain (Deck ΓL)) ∩ {z | 0 ≤ z.re} =
              openingPhysicalChamber R.geometry.atlas 0 ∩ openingTargetHalfDisk (openingStrength
                L) ∧
          ∀ Q : SL(2,ℝ),
            (Deck (B.group 0 (N + 2) hs X)).map (MulAut.conj (QuotientGroup.mk Q :
              PSL2)).toMonoidHom =
              holonomyGroup R.geometry.atlas →
            ∀ (φ : OrbitSurface Δ → ℝ) (M : NNReal) (Y : ℝ),
              1 < Y → L*Y ≤ ε → LipschitzWith M φ →
              (∀ q, φ q ∈ Icc (0:ℝ) 1) →
              (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
                φ (OrbitSurface.projection Δ (Q⁻¹ • openingRailPoint x y hy)) = 1) →
              HasLiftedOpeningH1Cutoff ΓL l
                (OrbitSurface.area Δ (Function.support φ))
                (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)) := by
  obtain ⟨ε,C,hε,hC,hOpen⟩ := joint_opening_gluing_and_energy
  refine ⟨ε,C,hε,hC,?_⟩
  intro N hs L hL B W F D J l p
  have hN : 1 ≤ N := by unfold WP.Stable at hs; omega
  obtain ⟨f,hf,hF,hG,h0,hB,hLaw⟩ := opening_physical_positive_mixture J hL hN
  refine ⟨f,hf,hF,hG,?_,h0,hB,hLaw,?_⟩
  · refine (actual_wp_degree_one_raw_law D f hf).trans ?_
    rw [← actual_finite_wp_labelled_shape_measure_sum N,
      Measure.map_sum hf.aemeasurable]
    apply congrArg (fun μ => labelledChartConstant N • Measure.sum μ)
    exact funext fun i => Measure.map_map hf (measurable_actual_finite_wp_labelled_shape_code i)
  · have hStrict : ∀ᵐ X ∂wpProbability G₀ 0 (N + 2),
        ∃ i y, actualFiniteWPLabelledShapeCode (N := N) i y = D.encode X := by
      unfold wpProbability
      apply Measure.ae_smul_measure
      have h := Measure.ae_smul_measure (labelled_opening_strict_cells_ae N)
        (labelledChartConstant N)
      rw [← D.labelled_pushforward] at h
      exact ae_of_ae_map D.measurable_encode.aemeasurable h
    filter_upwards [hOpen N hs L hL,hStrict] with X hX hY
    obtain ⟨ht,hg⟩ := hX
    obtain ⟨i,y,hey⟩ := hY
    obtain ⟨η,hη,hRange,_⟩ := hG i y
    let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
    let s : StrictFiniteTree 0 := ⟨⟨i.1.val,y.val⟩,y.property⟩
    have he : s = t := Subtype.ext (congrArg Prod.fst hey)
    refine ⟨ht,⟨η,?_,?_⟩,hg⟩
    · exact hη.trans (congrArg f hey)
    · change η.val.hom.range =
        (openingFoldSurfaceGroup (F.realize t).geometry.atlas (openingStrength L)
          (openingStrength_pos hL).le).val.group
      rw [← he]
      exact hRange


set_option maxHeartbeats 2600000 in
-- The original labelled cusps form the zero slice of the joint mixed WP model.
/-- The normalized WP opening law (O.1) at all nonnegative lengths.
The map at length zero is the identity. At positive length it reads
the original marked degree-one development of the very same tree code. -/
theorem joint_opening_mixture (N : ℕ) (hs : WP.Stable 0 (N + 2))
    (L : ℝ) (hL : 0 ≤ L) :
    let W := (W₀).typeData 0 (N + 2) hs
    let D := actualFiniteWPDictionary W
    let J := (J₀).typeSource 0 (N + 2) hs
    let l := oneBoundaryLengths (N + 2) L
    let p := cuspVolume G₀ 0 (N + 2) / wpVolume G₀ 0 (N + 2) l
    ∃ F : (G₀).Moduli 0 (N + 2) (fun _ => 0) → (G₀).Moduli 0 (N + 2) l,
      Measurable F ∧ (L = 0 → ∀ X, HEq (F X) X) ∧
      (∀ h : 0 < L, ∃ f : FiniteTree × Equiv.Perm (Fin N) → (G₀).Moduli 0 (N + 2) l,
        Measurable f ∧ F = f ∘ D.encode ∧ ∀ i y,
          PositiveDegreeOneOpeningGeometry J h i y (f (actualFiniteWPLabelledShapeCode i y))) ∧
      0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
      ∃ R : Measure ((G₀).Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G₀ (N + 2) L =
          ENNReal.ofReal p • Measure.map F (wpProbability G₀ 0 (N + 2)) +
            ENNReal.ofReal (1 - p) • R := by
  have hN : 1 ≤ N := by unfold WP.Stable at hs; omega
  rcases hL.eq_or_lt with h | h
  · subst L
    intro W D J l p
    obtain ⟨hp,F,hF,hLaw⟩ := opening_zero_identity G₀ (N + 2) (by omega)
    change p = 1 at hp
    exact ⟨F,F.measurable,fun _ => hF,fun h => (lt_irrefl _ h).elim,by rw [hp]; norm_num,
      by rw [hp]; norm_num,hLaw⟩
  · intro W D J l p
    obtain ⟨f,hf,hF,hg,h0,hB,hLaw⟩ := opening_physical_positive_mixture J h hN
    exact ⟨f ∘ D.encode,hF,fun he => (h.ne' he).elim,fun _ => ⟨f,hf,rfl,hg⟩,h0,hB,hLaw⟩

end WP.V5.CuspOpening
