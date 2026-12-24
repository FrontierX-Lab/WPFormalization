import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPMarkedPathRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAnalyticMarkedRatios
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOrderedOriginMarking

/-! Genuine separating Fenchel–Nielsen motion on the original marked cell
has smooth intrinsic ratios and stays in the actual strict finite cell locally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology ContDiff
open Filter
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

theorem actual_finite_terminal_word_is_peripheral {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (j : LeafIndex s) :
    ∃ i : Fin (s.numLeaves + 2), actualFiniteShapeWordEquiv x R.val (FreeGroup.of j) =
      R.val.cusps.peripheral.generator i := by
  let b := actualLeafIndexEquiv ⟨s, x⟩ j
  let k := R.val.leafLabels.symm b
  refine ⟨k.castSucc,?_⟩
  apply Subtype.ext
  rw [actual_finite_shape_word_equiv_leaf]
  change foldGenerator R.val.geometry.atlas b.val =
    (R.val.cusps.peripheral.generator k.castSucc : PSL2)
  have he := R.val.leaf_generator k
  change (R.val.cusps.peripheral.generator k.castSucc : PSL2) = _ at he
  rw [he,R.val.leafLabels.apply_symm_apply]

/-- The full period is the exact inverse primitive at the original labelled cusp. -/
theorem actual_finite_terminal_period_is_marked_origin_inv {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    actualFiniteShapeWordEquiv x R.val (actualFiniteWPFullTerminalPeriod s) =
      (R.val.cusps.peripheral.generator (Fin.last (s.numLeaves + 1)))⁻¹ := by
  let w := FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)
    (actualFiniteWPFullTerminalPeriod s)
  have hw : FreeGroup.map (fun v : OpeningFoldIndex ⟨s, x⟩ => v.val.val) w =
      actualFiniteOrderedLeafWord s [] * FreeGroup.of none := by
    rw [show w = FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)
      (actualFiniteShapeTerminalWord s) * FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)
        (FreeGroup.of (.inl ())) from map_mul _ _ _,
      map_mul,actual_finite_shape_terminal_word_address]
    simp only [FreeGroup.freeGroupCongr_apply,FreeGroup.map.of]
    rfl
  exact actual_finite_origin_ordered_period_peripheral_inv ⟨⟨s, x⟩, hx⟩ R.val R.property.2 w hw

set_option maxHeartbeats 1400000 in
-- The local strict path, original named peripheral words, and marked FN motion share the source group.
/-- The actual separating cuff motion admits a local strict finite log-ratio
path, with its literal FN speed and a fixed physical separating twist frame. -/
theorem exists_actual_finite_wp_separating_twist_path {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    {D : ReferencePants (openingOldReference R.val) R.val.cusps.peripheral 0}
    (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension 0 (s.numLeaves + 2)))
    (hSep : SeparatingPresentation.{0} (D.sides i)) :
    let base := actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R
    ∃ (σ : ℝ → MarkedRepresentation R.val.cusps.peripheral) (A : SL(2, ℝ))
      (Q : ℝ → SL(2, ℝ)) (z : ℝ → Coordinates s)
      (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
      (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩),
      (∀ t, SeparatingTwistRelation (D.sides i) base.val (σ t).val A t) ∧
      (∀ t, (F.chart (toMarkedClass (σ t))).val =
        ((F.chart (toMarkedClass base)).val.1,
          fun j => (F.chart (toMarkedClass base)).val.2 j + if j = i then t else 0)) ∧
      z 0 = bcFiniteForestLogLambdaRatios s x ∧ ContDiffAt ℝ 1 z 0 ∧
      Q 0 = 1 ∧ ContinuousAt Q 0 ∧
      ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val ∧
        toMarkedClass (σ t) = toMarkedClass
          (actualFiniteCommonShapeNativeMarkedRepresentation hx (Y t).property R (T t)) ∧
        ∀ w, (project (Q t))⁻¹ * (σ t).val.hom (actualFiniteShapeWordEquiv x R.val w) *
          project (Q t) = project (actualFiniteShapeRelativeWordSL s (z t) w) := by
  intro base
  classical
  obtain ⟨σ,A,hChart,hSepTw,hWord⟩ :=
    actual_separating_fn_twist_word_analytic_lift_with_frame F i hSep base
  let E := actualFiniteShapeWordEquiv x R.val
  let rho (t : ℝ) := (σ t).val.hom.comp E.toMonoidHom
  have hσ0 : (σ 0).val.hom = base.val.hom := by
    apply separating_hom_eq_of_same_side_values (D.sides i) hSep
    · exact (hSepTw 0).2.1
    · intro j
      have h := (hSepTw 0).2.2 j
      have hA : physicalAxisTranslation A 0 = 1 := by
        have hd : WP.Geometry.HyperbolicModel.Axial.diagonal 0 = 1 := by
          apply Subtype.ext
          ext a b
          fin_cases a <;> fin_cases b <;>
            norm_num [WP.Geometry.HyperbolicCollar.diagonal_val,Matrix.one_apply]
        change project (A * WP.Geometry.HyperbolicModel.Axial.diagonal 0 * A⁻¹) = 1
        rw [hd,mul_one,mul_inv_cancel,map_one]
      rwa [hA,one_mul,inv_one,mul_one] at h
  have hBase (j : LeafIndex s) : rho 0 (FreeGroup.of j) =
      project (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x)
        (FreeGroup.of j)) := by
    change (σ 0).val.hom (E (FreeGroup.of j)) = _
    rw [hσ0,actual_finite_shape_relative_word_projects s x hx R.val]
    exact actual_finite_common_shape_representation_word x x R.val R.val _
  have hL (w : FreeGroup (LeafIndex s)) : ∃ L : ℝ → SL(2, ℝ),
      (∀ t, project (L t) = rho t w) ∧ ActualSLWordAnalytic L := hWord (E w)
  have hC (j : LeafIndex s) : ContinuousAt (fun t => rho t (FreeGroup.of j)) 0 := by
    obtain ⟨L,hL,hAnalytic⟩ := hL (FreeGroup.of j)
    have hM : ContinuousAt L 0 := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      apply continuousAt_pi.mpr
      intro a
      apply continuousAt_pi.mpr
      intro b
      exact (hAnalytic a b 0).continuousAt
    have hP : Continuous (fun M : SL(2, ℝ) => project M) := QuotientGroup.continuous_mk
    have h := hP.continuousAt.comp' hM
    simpa only [hL] using h
  have hPeripheral (t : ℝ) (j : Fin (s.numLeaves + 2)) :
      IsParabolicPSL ((σ t).val.hom (R.val.cusps.peripheral.generator j)) := by
    exact ((σ t).property.typePreserving (R.val.cusps.peripheral.generator j)).2
      (R.val.cusps.peripheral.parabolic j)
  have hPar : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ j : LeafIndex s, IsParabolicPSL (rho t (FreeGroup.of j))) ∧
        IsParabolicPSL (rho t (actualFiniteWPFullTerminalPeriod s)) := by
    apply Filter.Eventually.of_forall
    intro t
    constructor
    · intro j
      obtain ⟨k,hk⟩ := actual_finite_terminal_word_is_peripheral x hx R j
      change IsParabolicPSL ((σ t).val.hom (E (FreeGroup.of j)))
      rw [hk]
      exact hPeripheral t k
    · change IsParabolicPSL ((σ t).val.hom (E (actualFiniteWPFullTerminalPeriod s)))
      rw [actual_finite_terminal_period_is_marked_origin_inv x hx R,map_inv]
      have hp := (isParabolicPSL_iff_originalAbsoluteTrace _).mp
        (hPeripheral t (Fin.last (s.numLeaves + 1)))
      apply (isParabolicPSL_iff_originalAbsoluteTrace _).mpr
      refine ⟨inv_ne_one.mpr hp.1,?_⟩
      obtain ⟨M,hM⟩ := QuotientGroup.mk_surjective
        ((σ t).val.hom (R.val.cusps.peripheral.generator (Fin.last (s.numLeaves + 1))))
      rw [←hM,←QuotientGroup.mk_inv,originalAbsoluteTrace_project,
        WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv]
      have he := hp.2
      rwa [←hM,originalAbsoluteTrace_project] at he
  obtain ⟨z,Q,hz,hQ,_,hQC,hNear⟩ :=
    exists_actual_finite_wp_marked_path_realization x hx R 0 rho hC hPar hBase
  have hDiff := actual_finite_wp_marked_analytic_path_ratios_contDiffAt x hx R z rho Q hz
    (hNear.mono fun _ h => h.1) (hNear.mono fun _ h => h.2) hL
  let Y (t : ℝ) : {y : Coordinates s // StrictAdmissible 0 s y} :=
    if h : ∃ y : Coordinates s, StrictAdmissible 0 s y ∧
      bcFiniteForestLogLambdaRatios s y = z t then
      ⟨h.choose,h.choose_spec.1⟩ else ⟨x,hx⟩
  let T (t : ℝ) : ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩ :=
    Classical.choice (exists_actual_finite_normalized_realization
      ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
  refine ⟨σ,A,Q,z,Y,T,hSepTw,hChart,hz,hDiff,hQ,hQC,?_⟩
  filter_upwards [hNear] with t ht
  have hZ : bcFiniteForestLogLambdaRatios s (Y t).val = z t := by
    simpa only [Y,dite_eq_left ht.1] using ht.1.choose_spec.2
  refine ⟨hZ.symm,?_,ht.2⟩
  let τ := actualFiniteCommonShapeNativeMarkedRepresentation hx (Y t).property R (T t)
  apply Quot.sound
  refine ⟨project (Q t),?_⟩
  intro a
  let w := E.symm a
  have he : E w = a := E.apply_symm_apply a
  have hTransport := ht.2 w
  rw [←hZ,actual_finite_shape_relative_word_projects s (Y t).val (Y t).property
    (T t).val] at hTransport
  change (project (Q t))⁻¹ * (σ t).val.hom (E w) * project (Q t) = _ at hTransport
  rw [←actual_finite_common_shape_representation_word x (Y t).val R.val (T t).val w,
    he] at hTransport
  exact hTransport.symm

end WP.V5.Brownian.BC.FiniteForestGeometry
