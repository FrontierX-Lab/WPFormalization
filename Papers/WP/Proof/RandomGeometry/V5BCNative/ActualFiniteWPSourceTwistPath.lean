import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSeparatingTwistPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAllCuffsSeparating

/-! The same original strict shape reconstructs the twist curve in the
fixed WP source's marked representation and its actual FN coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Stage1.CuspFourier
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
  {A : CofiniteSurfaceGroup} {P : PeripheralSystem A.val (s.numLeaves + 2)}
  (E : Deck A.val ≃* Deck (openingOldReference R.val).val)
  (ρ : MarkedRepresentation P)

set_option maxHeartbeats 1450000 in
-- The ambient marked path keeps the fixed original free words and exact terminal peripheral.
/-- In the fixed WP marked space, the genuine unit cuff twist stays in a
strict finite shape near its base point, with the exact geometric marking. -/
theorem exists_actual_finite_wp_source_separating_twist_path
    (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    {D : ReferencePants A P 0} (F : ClassicalFNCoordinates D)
    (i : Fin (pantsDimension 0 (s.numLeaves + 2))) :
    ∃ (σ : ℝ → MarkedRepresentation P) (B : SL(2, ℝ)) (Q : ℝ → SL(2, ℝ))
      (u : ℝ → Coordinates s)
      (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
      (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩),
      (∀ t, SeparatingTwistRelation (D.sides i) ρ.val (σ t).val B t) ∧
      (∀ t, (F.chart (toMarkedClass (σ t))).val =
        ((F.chart (toMarkedClass ρ)).val.1,
          fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then t else 0)) ∧
      u 0 = bcFiniteForestLogLambdaRatios s x ∧ ContDiffAt ℝ 1 u 0 ∧
      Q 0 = 1 ∧ ContinuousAt Q 0 ∧
      ∀ᶠ t in 𝓝 0, u t = bcFiniteForestLogLambdaRatios s (Y t).val ∧
        ∀ d, (project (Q t))⁻¹ * (σ t).val.hom d * project (Q t) =
          (actualFiniteCommonShapeRepresentation x (Y t).val R.val (T t).val).hom (E d) := by
  classical
  let G := actualFiniteShapeWordEquiv x R.val
  let e := G.trans E.symm
  have hG (w : FreeGroup (LeafIndex s)) : (E (e w) : PSL2) = (G w : PSL2) := by
    simp only [e,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  have hGen (j : LeafIndex s) : IsParabolicPSL (G (FreeGroup.of j) : PSL2) := by
    obtain ⟨k,hk⟩ := actual_finite_terminal_word_is_peripheral x hx R j
    rw [hk]
    exact R.val.cusps.peripheral.parabolic k
  have hSep : SeparatingPresentation.{0} (D.sides i) := by
    apply separating_presentation_of_marked_parabolic_basis (D.sides i)
      (D.simple i) (D.presentation i) e
    intro j
    exact (ρ.property.typePreserving _).mp (by rw [hE,hG]; exact hGen j)
  obtain ⟨σ,B,hChart,hTw,hWord⟩ :=
    actual_separating_fn_twist_word_analytic_lift_with_frame F i hSep ρ
  let f (r : ℝ) := (σ r).val.hom.comp e.toMonoidHom
  have hσ0 : (σ 0).val.hom = ρ.val.hom := by
    apply separating_hom_eq_of_same_side_values (D.sides i) hSep
    · exact (hTw 0).2.1
    · intro j
      have he := (hTw 0).2.2 j
      have h₀ : physicalAxisTranslation B 0 = 1 := by
        have hd : WP.Geometry.HyperbolicModel.Axial.diagonal 0 = 1 := by
          apply Subtype.ext
          ext a b
          fin_cases a <;> fin_cases b <;>
            norm_num [WP.Geometry.HyperbolicCollar.diagonal_val,Matrix.one_apply]
        change project (B * WP.Geometry.HyperbolicModel.Axial.diagonal 0 * B⁻¹) = 1
        rw [hd,mul_one,mul_inv_cancel,map_one]
      rwa [h₀,one_mul,inv_one,mul_one] at he
  have hBase (j : LeafIndex s) : f 0 (FreeGroup.of j) =
      project (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x)
        (FreeGroup.of j)) := by
    change (σ 0).val.hom (e (FreeGroup.of j)) = _
    rw [hσ0,hE,hG,actual_finite_shape_relative_word_projects s x hx R.val]
  have hL (w : FreeGroup (LeafIndex s)) : ∃ L : ℝ → SL(2, ℝ),
      (∀ t, project (L t) = f t w) ∧ ActualSLWordAnalytic L := hWord (e w)
  have hC (j : LeafIndex s) : ContinuousAt (fun t => f t (FreeGroup.of j)) 0 := by
    obtain ⟨L,hL,hAnalytic⟩ := hL (FreeGroup.of j)
    have hM : ContinuousAt L 0 := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      apply continuousAt_pi.mpr
      intro a
      apply continuousAt_pi.mpr
      intro b
      exact (hAnalytic a b 0).continuousAt
    have hP : Continuous (fun M : SL(2, ℝ) => project M) := QuotientGroup.continuous_mk
    simpa only [hL] using hP.continuousAt.comp' hM
  have hParabolic (r : ℝ) (w : FreeGroup (LeafIndex s))
      (hw : IsParabolicPSL (G w : PSL2)) : IsParabolicPSL (f r w) := by
    change IsParabolicPSL ((σ r).val.hom (e w))
    apply ((σ r).property.typePreserving (e w)).mpr
    exact (ρ.property.typePreserving _).mp (by rw [hE,hG]; exact hw)
  have hTerm : IsParabolicPSL (G (actualFiniteWPFullTerminalPeriod s) : PSL2) := by
    change IsParabolicPSL
      (actualFiniteShapeWordEquiv x R.val (actualFiniteWPFullTerminalPeriod s) : PSL2)
    rw [actual_finite_terminal_period_is_marked_origin_inv x hx R]
    have hp := (isParabolicPSL_iff_originalAbsoluteTrace _).mp
      (R.val.cusps.peripheral.parabolic (Fin.last (s.numLeaves + 1)))
    apply (isParabolicPSL_iff_originalAbsoluteTrace _).mpr
    refine ⟨inv_ne_one.mpr hp.1,?_⟩
    obtain ⟨M,hM⟩ := QuotientGroup.mk_surjective
      (R.val.cusps.peripheral.generator (Fin.last (s.numLeaves + 1)) : PSL2)
    change originalAbsoluteTrace ((R.val.cusps.peripheral.generator
      (Fin.last (s.numLeaves + 1)) : PSL2)⁻¹) = 2
    rw [←hM,←QuotientGroup.mk_inv,originalAbsoluteTrace_project,
      WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv]
    simpa only [←hM,originalAbsoluteTrace_project] using hp.2
  have hPar : ∀ᶠ r in 𝓝 (0 : ℝ),
      (∀ j : LeafIndex s, IsParabolicPSL (f r (FreeGroup.of j))) ∧
        IsParabolicPSL (f r (actualFiniteWPFullTerminalPeriod s)) :=
    Eventually.of_forall fun r => ⟨fun j => hParabolic r _ (hGen j),hParabolic r _ hTerm⟩
  obtain ⟨u,Q,hu,hQ,_,hQC,hNear⟩ :=
    exists_actual_finite_wp_marked_path_realization x hx R 0 f hC hPar hBase
  have hDiff := actual_finite_wp_marked_analytic_path_ratios_contDiffAt x hx R u f Q hu
    (hNear.mono fun _ h => h.1) (hNear.mono fun _ h => h.2) hL
  let Y (t : ℝ) : {y : Coordinates s // StrictAdmissible 0 s y} :=
    if h : ∃ y : Coordinates s, StrictAdmissible 0 s y ∧
      bcFiniteForestLogLambdaRatios s y = u t then
      ⟨h.choose,h.choose_spec.1⟩ else ⟨x,hx⟩
  let T (t : ℝ) : ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩ :=
    Classical.choice (exists_actual_finite_normalized_realization _)
  refine ⟨σ,B,Q,u,Y,T,hTw,hChart,hu,hDiff,hQ,hQC,?_⟩
  filter_upwards [hNear] with t ht
  have hZ : bcFiniteForestLogLambdaRatios s (Y t).val = u t := by
    simpa only [Y,dite_eq_left ht.1] using ht.1.choose_spec.2
  refine ⟨hZ.symm,fun d => ?_⟩
  let w := e.symm d
  have hW : G w = E d := Subtype.ext ((hG w).symm.trans
    (congrArg (fun g : Deck A.val => (E g : PSL2)) (e.apply_symm_apply d)))
  have he := ht.2 w
  change (project (Q t))⁻¹ * (σ t).val.hom (e w) * project (Q t) = _ at he
  rw [e.apply_symm_apply,←hZ,actual_finite_shape_relative_word_projects s (Y t).val
    (Y t).property (T t).val,←actual_finite_common_shape_representation_word x (Y t).val
    R.val (T t).val w,hW] at he
  exact he

end WP.V5.Brownian.BC.FiniteForestGeometry
