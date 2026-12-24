import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningIntrinsicPairings
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceCoordinates
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningSmoothReadout
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningLabelRecovery
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.TrinionOpeningMixture

/-! A physical degree-one opening in terminal pants, with the original
strict shape density, and the resulting positive probability mixture. -/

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

/-- Flatten the intrinsic contractions on the open strict log domain.
The extension outside the domain has no effect on the derivative. -/
theorem opening_forward_of_intrinsic {N : ℕ} {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val (N + 2)} {D : ReferencePants R P 0}
    {l : Fin (N + 2) → ℝ} (F : BorderedWP.ClassicalFNCoordinates D l)
    (i : ActualFiniteWPLabelledShape N)
    (chart : ActualFiniteWPStrictShapeCell i → BorderedWP.MarkedClass P l)
    (f : Coordinates i.1.val → FNCoordinateSpace 0 (N + 2))
    (h : ∀ y : ActualFiniteWPStrictShapeCell i,
      let z := bcFiniteForestLogLambdaRatios i.1.val y.val
      (F.chart (chart y)).val = f z ∧ HasStrictFDerivAt f (fderiv ℝ f z) z)
    (hc : ∀ (y : ActualFiniteWPStrictShapeCell i) (j : I(N)),
      let B := fderiv ℝ f (bcFiniteForestLogLambdaRatios i.1.val y.val)
      ∃ (U : Coordinates i.1.val) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ B U = (0,Pi.single j 1) ∧
        ∀ v : Coordinates i.1.val, (∑ k : Fin i.1.val.numNodes,
          -2 * ((U k).1 * (v k).2 - (U k).2 * (v k).1)) = -ε * (B v).1 j) :
    OpeningForwardTwists F i chart := by
  intro y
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
  choose U ε hε hU hV using hc y
  refine ⟨_,fun j => B (U j),ε,hs,fun j => ⟨hε j,?_⟩,?_⟩
  · change fderiv ℝ f z (B.symm (B (U j))) = _
    rw [B.symm_apply_apply]
    exact hU j
  · intro j v
    obtain ⟨v,rfl⟩ := B.surjective v
    change (actualOriginLogLambdaMatrix (Fin i.1.val.numNodes)).toBilin' (B (U j)) (B v) =
      -ε j * (fderiv ℝ f z (B.symm (B v))).1 j
    rw [B.symm_apply_apply]
    exact (actual_finite_wp_log_pair_flat_bilin _ _ _).trans (hV j v)

section
open WP.V5.Brownian.BC.FiniteForestCoding

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

set_option maxHeartbeats 1500000 in
-- The marked cusp source and the opening must retain the identical labelled deck change.
/-- Marked representatives with the original cusped geometric marking
retained alongside the positive development. -/
theorem opening_simultaneous_markings {s : Shape}
    (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs)
    (p : Equiv.Perm (Fin s.numLeaves)) {L : ℝ} (hL : 0 < L) :
    ∃ (E : Deck W.reference.val ≃* Deck (openingOldReference R.val).val)
      (ρ : MarkedRepresentation W.referencePeripheral)
      (f : {y : Coordinates s // StrictAdmissible 0 s y} →
        BorderedWP.MarkedRepresentation W.referencePeripheral
          (oneBoundaryLengths (s.numLeaves + 2) L)),
      (∀ a, ρ.val.hom a = (E a : PSL2)) ∧ (∀ j, IsConj (E (W.referencePeripheral.generator j))
        (R.val.cusps.peripheral.generator (labelMap s.numLeaves p j))) ∧ ∀ y,
      (∀ a, (f y).val.hom a =
        (openingFoldRepresentation (S y).val (openingStrength L) (openingStrength_pos hL).le).hom
          (actualFiniteCommonShapeDeckChange x y.val R.val (S y).val (E a))) ∧
      (f y).val.hom.range =
        (openingFoldSurfaceGroup (S y).val.geometry.atlas (openingStrength L)
          (openingStrength_pos hL).le).val.group := by
  let σ := actualFiniteCuspLabelEquiv s.numLeaves p
  have hσ : σ 0 = 0 := by
    change labelMap s.numLeaves p 0 = 0
    simp [labelMap]
  have hLen (i : Fin (s.numLeaves + 2)) :
      oneBoundaryLengths _ L (σ i) = oneBoundaryLengths _ L i := by
    have he : (σ i).val = 0 ↔ i.val = 0 :=
      ⟨fun h => congrArg Fin.val (σ.injective ((Fin.ext h : σ i = 0).trans hσ.symm)),
       fun h => congrArg Fin.val ((congrArg σ (Fin.ext h : i = 0)).trans hσ)⟩
    simp only [oneBoundaryLengths,he]
  obtain ⟨E,ρ,hE,hLabels⟩ := exists_actual_finite_wp_reference_marking_reindexed R.val W σ
  let Y := {y : Coordinates s // StrictAdmissible 0 s y}
  let J (y : Y) := actualFiniteCommonShapeDeckChange x y.val R.val (S y).val
  let η (y : Y) := canonicalOpeningMarkedRepresentation ⟨⟨s,y.val⟩,y.property⟩ (S y).val hL
  have hExist (y : Y) :
      ∃ ν : BorderedWP.MarkedRepresentation W.referencePeripheral
          (oneBoundaryLengths (s.numLeaves + 2) L),
        (∀ a, ν.val.hom a = (η y).val.hom (J y (E a))) ∧
          BorderedWP.markedImage ν = BorderedWP.markedImage (η y) := by
    let ψ := @actualFiniteWPSourceFixedMarkedShape s x y.val hx y.property
      (inst x) (inst y.val) R (S y) W.reference W.referencePeripheral E ρ hE
    refine rebase_mixed_opening W.referencePeripheral (S y).val.cusps.peripheral σ
      (E.trans (J y)) ψ (fun _ => rfl) ?_ (η y) hLen
    intro i
    have hP := @actual_finite_common_shape_deck_change_peripherals s x y.val hx y.property
      (inst x) (inst y.val) R (S y) (σ i)
    obtain ⟨c,hc⟩ := isConj_iff.mp (hLabels i)
    apply isConj_iff.mpr
    refine ⟨J y c,?_⟩
    have h := congrArg (J y) hc
    rw [map_mul,map_mul,map_inv] at h
    exact h.trans hP
  choose f hf hI using hExist
  refine ⟨E,ρ,f,hE,hLabels,fun y => ⟨hf y,?_⟩⟩
  have hRange : (f y).val.hom.range = (η y).val.hom.range :=
      congrArg (fun Γ : SurfaceGroup => Γ.val.group) (hI y)
  exact hRange.trans (openingFoldRepresentation_range _ _ _)

end

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

set_option maxHeartbeats 2300000 in
-- All chart and representation parameters stay on the original marked source.
/-- The actual physical degree-one chart carries the exact mixed
marked volume on every strict labelled cell. -/
theorem opening_marked_positive_density (hN : 2 ≤ N) (i : ActualFiniteWPLabelledShape N) :
    ∃ f : ActualFiniteWPStrictShapeCell i →
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      MeasurableEmbedding f ∧
      (∀ y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (f y)))) ∧
      (BorderedWP.markedFNMeasure
        (J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) L hL.le))).restrict (range f) =
        (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map f := by
  classical
  by_cases hx : Nonempty (ActualFiniteWPStrictShapeCell i)
  · rcases i with ⟨⟨s,rfl⟩,p⟩
    obtain ⟨x⟩ := hx
    let R := actualFiniteWPNormalizedRealization ⟨⟨s,x.val⟩,x.property⟩
    let S (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
      actualFiniteWPNormalizedRealization ⟨⟨s,y.val⟩,y.property⟩
    obtain ⟨E,ρ,f,hE,hLabels,hF⟩ := opening_simultaneous_markings x.val x.property
      (fun _ => inferInstance) R S W p hL
    obtain ⟨D,j,r,H,h,hr,hq,hH⟩ := opening_marked_terminal_data W.pants x.val x.property
      R hN ρ E hE
    let hl := oneBoundaryLengths_nonneg (s.numLeaves + 2) L hL.le
    let C := Classical.choice (opening_all_marked_charts D hl)
    let Z := Classical.choice (opening_all_marked_charts D (L := fun _ => 0) (fun _ => le_rfl))
    let F := BorderedWP.cofiniteCoordinatesOfActualZeroSlice Z
    obtain ⟨G,w,b,_,hw⟩ := opening_smooth_centered_readout R.val (fun y => (S y).val) E
      (openingStrength_pos hL).le hl f (fun y => (hF y).1) C
    let g := openingCenteredFN (openingStrength L) w b
    let k (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
      BorderedWP.toMarkedClass (f y)
    have hc := opening_intrinsic_mixed_contractions x.property R E ρ hN hE j r H h hr hq hH
      (openingStrength_pos hL).le S f (fun y => (hF y).1) F G g hw
    have hu := opening_forward_of_intrinsic G (N := s.numLeaves) (⟨s,rfl⟩,p) k g hw hc
    have hi := opening_marked_family_injective hN x.val R.val (fun _ => inferInstance)
      S E f (openingStrength_pos hL) (fun y => (hF y).1)
    have hm := opening_marked_angle_law F G (N := s.numLeaves) (⟨s,rfl⟩,p) k
      (opening_cuff_readout_of_forward G (N := s.numLeaves) (⟨s,rfl⟩,p) k hi hu)
    refine ⟨k,hm.1,fun y => ⟨f y,rfl,(hF y).2,fun j => ?_⟩,?_⟩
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
    · rw [opening_marked_chart_measure hl _ G]
      exact hm.2
  · let f (y : ActualFiniteWPStrictShapeCell i) :
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L) := (hx ⟨y⟩).elim
    let G := J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) L hL.le)
    have hi : Function.Injective f := fun y _ _ => (hx ⟨y⟩).elim
    have hm := opening_marked_angle_law W.fn G i f
      (opening_cuff_readout_of_forward G i f hi (fun y => (hx ⟨y⟩).elim))
    exact ⟨f,hm.1,fun y => (hx ⟨y⟩).elim,hm.2⟩

set_option maxHeartbeats 1500000 in
-- In the three-ended case the opening has the unique labelled mixed class.
/-- Formula (O.1) at every positive boundary length. The opening is
given by the actual marked development, with its original peripheral labels. -/
theorem opening_physical_positive_mixture (hN : 1 ≤ N) :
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
            ENNReal.ofReal (1 - p) • R := by
  by_cases hn : 2 ≤ N
  · choose chart hm hg hd using opening_marked_positive_density J hL hn
    have hu := positive_opening_unmarked_injective J hL hn chart hg
    exact opening_mixture_from_marked_cells J hL hN chart hm hg
      (opening_separated_of_unmarked_injective J hL hN chart hu) hd
  · have h : N = 1 := by omega
    subst N
    intro D l p
    obtain ⟨f,hf,hF,hg⟩ := exists_actual_measurable_degree_one_opening J hL hN
    obtain ⟨g,hm,_,hG⟩ := trinion_positive_chart_pushforward J hL.le
    obtain ⟨hLaw,h0,hB⟩ := actual_wp_opening_probability_mixture_quadratic D hN hL.le g hm hG
    let e := J.toOriginal l (oneBoundaryLengths_nonneg _ _ hL.le)
    let _ := BorderedWP.actual_moduli_pants_subsingleton (L := l) W.pants
    have he : openActualWPCusp D g = f ∘ D.encode :=
      funext fun _ => e.symm.injective (Subsingleton.elim _ _)
    rw [he] at hLaw
    exact ⟨f,hf,hF,hg,h0,hB,hLaw⟩

end WP.V5.CuspOpening
