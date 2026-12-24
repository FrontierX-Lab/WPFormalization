import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningSmoothReadout
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningLabelRecovery

/-! Genuine physical charts with continuous reference marking and strict
derivatives on their original log-ratio domains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.OpeningHead

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)
local notation "I(" n ")" => Fin (pantsDimension 0 (n + 2))

section Forward

variable {N : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (N + 2)} {D : ReferencePants R P 0}
  {l : Fin (N + 2) → ℝ}
  (F : BorderedWP.ClassicalFNCoordinates D l)
  (i : ActualFiniteWPLabelledShape N)
  (chart : ActualFiniteWPStrictShapeCell i → BorderedWP.MarkedClass P l)

/-- The remaining algebraic identity on the actual derivative of the
centered chart. No regularity or separation hypothesis is part of it. -/
def OpeningCuffPairing : Prop :=
  ∀ y : ActualFiniteWPStrictShapeCell i,
    let G := fderiv ℝ (openingPhysicalFN F i chart) (openingAngleLog i y)
    ∃ (V : I(N) → Flat(i.1.val)) (ε : I(N) → ℝ),
      (∀ j, (ε j = 1 ∨ ε j = -1) ∧ G (V j) = (0, Pi.single j 1)) ∧
      ∀ j v, (actualOriginLogLambdaMatrix (Fin i.1.val.numNodes)).toBilin' (V j) v =
        -ε j * (G v).1 j

/-- Passing to the physical extension off the strict log domain
does not affect its derivative. -/
theorem opening_strict_readout
    (f : Coordinates i.1.val → FNCoordinateSpace 0 (N + 2))
    (h : ∀ y : ActualFiniteWPStrictShapeCell i,
      let z := bcFiniteForestLogLambdaRatios i.1.val y.val
      (F.chart (chart y)).val = f z ∧ HasStrictFDerivAt f (fderiv ℝ f z) z)
    (y : ActualFiniteWPStrictShapeCell i) :
    HasStrictFDerivAt (openingPhysicalFN F i chart)
      (fderiv ℝ (openingPhysicalFN F i chart) (openingAngleLog i y)) (openingAngleLog i y) := by
  let B := actualFiniteWPLogPairFlat i.1.val
  let z := bcFiniteForestLogLambdaRatios i.1.val y.val
  have he : openingPhysicalFN F i chart =ᶠ[𝓝 (openingAngleLog i y)] f ∘ B.symm := by
    filter_upwards [(opening_angle_log_volume i).2.1.mem_nhds (mem_range_self y)] with x hx
    obtain ⟨w,rfl⟩ := hx
    rw [opening_physical_fn_apply,Function.comp_apply,openingAngleLog]
    change (F.chart (chart w)).val = f (B.symm (B _))
    rw [B.symm_apply_apply]
    exact (h w).1
  have h₁ : HasStrictFDerivAt f (fderiv ℝ f z) (B.symm (openingAngleLog i y)) := by
    change HasStrictFDerivAt f (fderiv ℝ f z) (B.symm (B z))
    rw [B.symm_apply_apply]
    exact (h y).2
  have hs := (h₁.comp (openingAngleLog i y) B.symm.hasStrictFDerivAt).congr_of_eventuallyEq he.symm
  rw [hs.hasFDerivAt.fderiv]
  exact hs

end Forward

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

set_option maxHeartbeats 1600000 in
-- The chart is built on the physical word representatives before forgetting the marking.
/-- The strict marked family has a smooth readout with an actual
centered physical FN chart of the same reference pants. -/
theorem exists_smooth_opened_marked_cell (hN : 2 ≤ N)
    (i : ActualFiniteWPLabelledShape N) :
    ∃ f : ActualFiniteWPStrictShapeCell i →
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      Continuous f ∧ Function.Injective f ∧ (∀ y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (f y)))) ∧
      ∃ F : BorderedWP.ClassicalFNCoordinates W.pants (oneBoundaryLengths (N + 2) L),
        ∀ y, HasStrictFDerivAt (openingPhysicalFN F i f)
          (fderiv ℝ (openingPhysicalFN F i f) (openingAngleLog i y)) (openingAngleLog i y) := by
  classical
  by_cases hx : Nonempty (ActualFiniteWPStrictShapeCell i)
  · rcases i with ⟨⟨s,rfl⟩,p⟩
    obtain ⟨x⟩ := hx
    let R := actualFiniteWPNormalizedRealization ⟨⟨s,x.val⟩,x.property⟩
    let S (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
      actualFiniteWPNormalizedRealization ⟨⟨s,y.val⟩,y.property⟩
    obtain ⟨E,f,hf,hLabels,hF⟩ := exists_positive_marked_shape_family x.val x.property
      (fun _ => inferInstance) R S W p hL
    have hπ : Continuous (fun η : BorderedWP.MarkedRepresentation W.referencePeripheral
        (oneBoundaryLengths (s.numLeaves + 2) L) => BorderedWP.toMarkedClass η) :=
      continuous_quot_mk
    refine ⟨fun y => BorderedWP.toMarkedClass (f y),hπ.comp hf,
      opening_marked_family_injective hN x.val R.val (fun _ => inferInstance) S E f
        (openingStrength_pos hL) (fun y => (hF y).1),fun y => ⟨f y,rfl,(hF y).2,fun j => ?_⟩,?_⟩
    · let K := actualFiniteCommonShapeDeckChange x.val y.val R.val (S y).val
      have hP := actual_finite_common_shape_deck_change_peripherals x.property y.property R (S y)
        (labelMap s.numLeaves p j)
      obtain ⟨c,hc'⟩ := isConj_iff.mp (hLabels j).symm
      have he := congrArg K hc'
      rw [map_mul,map_mul,map_inv] at he
      refine ⟨K c,?_⟩
      rw [(hF y).1]
      apply congrArg (openingFoldRepresentation (S y).val (openingStrength L)
        (openingStrength_pos hL).le).hom
      change K _ = K c * (S y).val.cusps.peripheral.generator (labelMap s.numLeaves p j) * _
      rw [← he]
      exact congrArg (fun b => K c * b * (K c)⁻¹) hP
    · let hl := oneBoundaryLengths_nonneg (s.numLeaves + 2) L hL.le
      obtain ⟨F,w,r,_,hw⟩ := opening_smooth_centered_readout R.val (fun y => (S y).val) E
        (openingStrength_pos hL).le hl f (fun y => (hF y).1) (J.family.coordinates _ hl)
      refine ⟨F,?_⟩
      exact opening_strict_readout F _ _ (openingCenteredFN (openingStrength L) w r) hw
  · let f (y : ActualFiniteWPStrictShapeCell i) :
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L) := (hx ⟨y⟩).elim
    refine ⟨f,?_,fun y _ _ => (hx ⟨y⟩).elim,fun y => (hx ⟨y⟩).elim,
      J.family.coordinates _ (oneBoundaryLengths_nonneg _ _ hL.le),
      fun y => (hx ⟨y⟩).elim⟩
    exact continuous_iff_continuousAt.mpr (fun y => (hx ⟨y⟩).elim)

/-- The general positive opening mixture reduces to the pointwise signed
cuff contractions of the centered matrices. The differentiability of
the actual coordinates and all separation properties are conclusions. -/
theorem opening_mixture_from_cuff_pairings (hN : 2 ≤ N) :
    ∃ chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      (∀ i, Continuous (chart i)) ∧ (∀ i, Function.Injective (chart i)) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (chart i y)))) ∧
      Function.Injective (fun z : Σ i, ActualFiniteWPStrictShapeCell (N := N) i =>
        BorderedWP.forgetMarking _ _ (chart z.1 z.2)) ∧
      ∃ F : ActualFiniteWPLabelledShape N →
          BorderedWP.ClassicalFNCoordinates W.pants (oneBoundaryLengths (N + 2) L),
      (∀ i y, HasStrictFDerivAt (openingPhysicalFN (F i) i (chart i))
        (fderiv ℝ (openingPhysicalFN (F i) i (chart i)) (openingAngleLog i y))
        (openingAngleLog i y)) ∧
      ((∀ i, OpeningCuffPairing (F i) i (chart i)) →
      let D := actualFiniteWPDictionary W
      let l := oneBoundaryLengths (N + 2) L
      let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
        Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
        (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
          (decode (actualFiniteWPLabelledShapeCode i y))) ∧
        0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
        ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G (N + 2) L =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) := by
  choose chart hc hi hg hCoord using exists_smooth_opened_marked_cell J hL hN
  choose F hf using hCoord
  have hu := positive_opening_unmarked_injective J hL hN chart hg
  refine ⟨chart,hc,hi,hg,hu,F,hf,?_⟩
  intro hp
  have hw (i) : OpeningForwardTwists (F i) i (chart i) := by
    intro y
    obtain ⟨V,ε,hV,hε⟩ := hp i y
    exact ⟨_,V,ε,hf i y,hV,hε⟩
  have hm (i : ActualFiniteWPLabelledShape N) :=
    opening_marked_angle_law W.fn _ i (chart i)
      (opening_cuff_readout_of_forward _ i (chart i) (hi i) (hw i))
  refine opening_mixture_from_marked_cells J hL (by omega) chart
    (fun i => (hm i).1) hg (opening_separated_of_unmarked_injective J hL (by omega) chart hu) ?_
  intro i
  rw [WP.V5.BoundaryRelabelProposal.actual_bordered_markedFNMeasure_independent_twist_origin
    _ (F i)]
  exact (hm i).2

end WP.V5.CuspOpening
