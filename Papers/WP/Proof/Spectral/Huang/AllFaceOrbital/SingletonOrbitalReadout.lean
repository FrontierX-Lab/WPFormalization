import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.NativeSingletonBorel
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairReadout
import Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Read the signed singleton orbital against the genuine counting kernel
as the finite original primitive sum, using actual unoriented deck classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v

namespace WP.V5.AllFaceOrbital

open WP.External.HyperbolicPacking WP.External.ShortFullFillingGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.BasedCarrier
open WP.V5.Local.WordLines WP.V5.Local.SamplingCounting WP.V5.Local.AxisIntersection
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.FullWordCut
open WP.V5.Local.RootClosed WP.V5.NSSecond WP.V5.ReindexedCut WP.V5.ActualCutFibres

variable (Γ : CoreGroup) {B : BorderedGeometry.{u, v}}
  (C : CoreCoordinateRealization B.surface Γ.val) (R : BoundaryRealization B)

private theorem actualShort_axis {T : ℝ} {b : PSL2}
    (hb : (Γ, b) ∈ nativePrimitiveShort T) : ∃ a : PSLAxis Γ.val, (a.deck : PSL2) = b := by
  obtain ⟨hP,⟨f,hf,L,hL,hMove⟩,_⟩ := hb
  refine ⟨⟨⟨b,hP.1⟩,f,hf,L,hL,hMove,?_⟩,rfl⟩
  intro c m hm hC
  exact hP.2.2 c.val c.property m hm (congrArg Subtype.val hC)

open Classical in
/-- A complete marked class dictionary turns the actual group-counting
integral into the native finite signed orbital. -/
theorem nativeFullCoreSingletonOrbital_eq_marked_sum
    (hFill : ∀ a : PSLAxis Γ.val, FullFilling B R (B.curves.classOf (C.markedAxisEquiv a)) ↔
      componentCoreFull Γ.val (exactAxisWords (fun _ : Fin 1 => (a.deck : PSL2))))
    (f : ℝ → ℝ) (T : ℝ) :
    nativeFullCoreSingletonOrbital f T Γ =
      ∑ a ∈ (B.curves.short T).filter (FullFilling B R), weightAtLength f T (B.curves.length a) := by
  classical
  let a (γ : B.curves.Primitive) := C.markedAxisEquiv.symm (B.curves.representative γ)
  have ha (γ : B.curves.Primitive) : B.curves.classOf (C.markedAxisEquiv (a γ)) = γ := by
    change B.curves.classOf (C.markedAxisEquiv (C.markedAxisEquiv.symm (B.curves.representative γ))) = γ
    rw [C.markedAxisEquiv.apply_symm_apply,B.curves.class_representative]
  have hCanon (γ : B.curves.Primitive) : ∃ b : Deck Γ.val,
      pslConjugateOrInverse (a γ).deck b ∧ canonicalDeckRepresentative Γ.val b :=
    exists_canonicalDeckRepresentative (a γ).deck
  choose b hb hCan using hCanon
  have hAxes (γ : B.curves.Primitive) :
      ∃ v : PSLAxis Γ.val, v.deck = b γ ∧ v.period = (a γ).period :=
    exists_axis_of_related_deck (a γ) (b γ) (hb γ)
  choose v hvDeck hvPeriod using hAxes
  have hClass (γ : B.curves.Primitive) : B.curves.classOf (C.markedAxisEquiv (v γ)) = γ := by
    have he := (C.marked_axis_class_eq_iff B.curves (v γ) (a γ)).mpr (by
      rw [hvDeck]
      exact pslConjugate_symm (hb γ))
    exact he.trans (ha γ)
  let toCode (γ : B.curves.Primitive) : PSL2 := b γ
  have hInj : Function.Injective toCode := by
    intro γ δ h
    have hDeck : b γ = b δ := Subtype.ext h
    have hRel : pslConjugateOrInverse (a γ).deck (a δ).deck :=
      pslConjugate_trans (hb γ) (pslConjugate_symm (hDeck.symm ▸ hb δ))
    exact (ha γ).symm.trans (((C.marked_axis_class_eq_iff B.curves _ _).mpr hRel).trans (ha δ))
  let S := (B.curves.short T).filter (FullFilling B R)
  let J := S.map ⟨toCode,hInj⟩
  have hL (γ : B.curves.Primitive) : pslWaistLength (toCode γ) = B.curves.length γ := by
    have he := pslWaistLength_eq_period (v γ).deck (v γ).axis
      (v γ).isometry (v γ).period (v γ).period_pos (v γ).translates
    rw [hvDeck,hvPeriod] at he
    exact he.trans (by rw [←(C.marked_axis_class_length_trace B.curves (a γ)).1,ha])
  have hAx (γ : B.curves.Primitive) : IsAxial (toCode γ) := by
    rw [show toCode γ = ((v γ).deck : PSL2) from (congrArg Subtype.val (hvDeck γ)).symm]
    exact ⟨(v γ).axis,(v γ).isometry,(v γ).period,(v γ).period_pos,(v γ).translates⟩
  have hFull (γ : B.curves.Primitive) : FullFilling B R γ ↔
      componentCoreFull Γ.val (exactAxisWords (fun _ : Fin 1 => toCode γ)) := by
    simpa only [hClass,hvDeck] using hFill (v γ)
  have hShort (γ : B.curves.Primitive) : (Γ, toCode γ) ∈ nativePrimitiveShort T ↔
      γ ∈ B.curves.short T := by
    have hP := (native_primitive_iff_psl _ _).mp (axis_native_primitive _ (v γ))
    rw [hvDeck] at hP
    change (_ ∧ _ ∧ _ ∧ _) ↔ _
    rw [and_iff_right hP,and_iff_right (hAx γ),and_iff_right (hCan γ),hL]
    exact (B.curves.mem_short T γ).symm
  have hShortFull (γ : B.curves.Primitive) : (Γ, toCode γ) ∈ nativeFullCorePrimitiveShort T ↔ γ ∈ S := by
    change ((Γ, toCode γ) ∈ nativePrimitiveShort T ∧
      componentCoreFull Γ.val (exactAxisWords (fun _ : Fin 1 => toCode γ))) ↔ γ ∈ S
    rw [hShort,←hFull]
    exact Finset.mem_filter.symm
  have hSet : {d : PSL2 | (Γ, d) ∈ nativeFullCorePrimitiveShort T} = ↑J := by
    ext d
    constructor
    · intro hd
      obtain ⟨u,hu⟩ := actualShort_axis Γ hd.1
      let γ := B.curves.classOf (C.markedAxisEquiv u)
      have hI : pslConjugateOrInverse u.deck (a γ).deck :=
        (C.marked_axis_class_eq_iff B.curves _ _).mp (ha γ).symm
      have hU : canonicalDeckRepresentative Γ.val u.deck := hu.symm ▸ hd.1.2.2.1
      have hSame := canonicalDeckRepresentative_unique u.deck (b γ)
        (pslConjugate_trans hI (hb γ)) hU (hCan γ)
      have hEq : toCode γ = d := (congrArg Subtype.val hSame).symm.trans hu
      have hγ : γ ∈ S := (hShortFull γ).mp (hEq.symm ▸ hd)
      exact Finset.mem_map.mpr ⟨γ,hγ,hEq⟩
    · intro hd
      obtain ⟨γ,hγ,rfl⟩ := Finset.mem_map.mp hd
      exact (hShortFull γ).mpr hγ
  let μ := subgroupCounting Γ.val.val
  have hCount (d : PSL2) (hd : d ∈ J) : μ {d} = 1 := by
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_map.mp hd
    have hm : toCode γ ∈ Γ.val.val.group := (b γ).property
    change subgroupCounting Γ.val.val {toCode γ} = 1
    rw [subgroupCounting_apply _ _ (measurableSet_singleton _)]
    have hInter : (Γ.val.val.group : Set PSL2) ∩ {toCode γ} = {toCode γ} := by
      exact inter_eq_right.mpr (singleton_subset_iff.mpr hm)
    rw [hInter,encard_singleton]
    norm_num
  let W (d : PSL2) := weightAtLength f T (pslWaistLength d)
  have hInt : IntegrableOn W (J : Set PSL2) μ := by
    rw [←(J : Set PSL2).biUnion_of_singleton]
    apply (integrableOn_finset_iUnion (s := J) (t := fun d => ({d} : Set PSL2))).2
    intro d hd
    exact integrableOn_singleton (hx := by rw [hCount d hd]; exact ENNReal.one_lt_top)
  unfold nativeFullCoreSingletonOrbital
  have hIndicator : (fun d : PSL2 => (nativeFullCorePrimitiveShort T).indicator
      (fun p => weightAtLength f T (pslWaistLength p.2)) (Γ, d)) = (J : Set PSL2).indicator W := by
    funext d
    have he : (Γ, d) ∈ nativeFullCorePrimitiveShort T ↔ d ∈ (J : Set PSL2) := Set.ext_iff.mp hSet d
    simp only [indicator,he,W]
  rw [hIndicator,integral_indicator J.finite_toSet.measurableSet]
  rw [setIntegral_finset J hInt]
  calc
    (∑ x ∈ J, μ.real {x} • W x) = ∑ x ∈ J, W x := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [measureReal_def,hCount d hd]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro γ _
      change weightAtLength f T (pslWaistLength (toCode γ)) = _
      rw [hL]

end WP.V5.AllFaceOrbital
