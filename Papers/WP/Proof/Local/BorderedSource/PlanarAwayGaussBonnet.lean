import Papers.WP.Proof.Local.BorderedSource.PlanarOriginalCore
import Papers.WP.Proof.Local.BorderedSource.OneCuffAwayGaussBonnet
import Papers.WP.Proof.Local.BorderedSource.RelativeRefinedChamber
import Papers.WP.Proof.Local.BorderedSource.TwoRelativeCutLifts

/-! The actual fixed-positive planar cap's away-side area is the
Gauss–Bonnet count of its original labelled cusp subset. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Classical

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.CoreCover WP.V5.Local.CuspLabels WP.V5.Local.BasedCarrier
open WP.V5.Stage1 WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut (insert_single_refinement_two_lifts_genus_zero)
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory (ambient_images_eq_of_meet)

local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "slArea" => WP.Geometry.HyperbolicModel.OrbitSurface.area
universe u v w

private theorem canonical_total_eq_of_same_lift
    (Γ₁ Γ₂ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₁] [DiscreteTopology Γ₂] [IsCancelSMul Γ₁ ℍ] [IsCancelSMul Γ₂ ℍ]
    (D₁ D₂ : Set ℍ) (hΓ : Γ₁ = Γ₂) (hD : D₁ = D₂) :
    canonicalArea Γ₁ D₁ univ = canonicalArea Γ₂ D₂ univ := by
  subst Γ₂
  subst D₂
  rfl

/-- On the same original fixed-positive planar slice, the selected
positive away shore has the exact area used by the paper. The ordinary
finite-type core and labelled Fricke facts are the existing inputs. -/
theorem actual_planar_one_cuff_away_area_cusp_count
    {Ppsi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B₀ : SourceBundle A hc}
    {k : ℕ} {hk : WP.Stable 0 (k+1)} (S : ClassicalWPTypeSource B₀ 0 (k+1) hk)
    (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths k L))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    {B : BorderedGeometry.{u,w}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let Γ := BorderedWP.markedImage ρ
    let root := curveParam B (R.curve j) 0
    let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let P₀ := markedCuspPeripherals hL ρ
    0 < B.surface.area U →
    ∃ (x y : ℍ) (hy : y ∈ CutTree.cutOpen Γ cut),
      (∃ hx : x ∈ coreDomain Γ.val.group,
        C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩ = root) ∧
      projection Γ y ∈ (projection Γ '' axisSet (a.deck : PSL2))ᶜ \
        WP.V5.Local.ConformalWitness.ScreenedFiniteCap.waistOpenSide Γ (a.deck : PSL2) x ∧
      (B.surface.area U).toReal =
        2 * Real.pi * ((cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hy⟩) : ℝ) - 1) := by
  dsimp only
  intro hPos
  let Γ := BorderedWP.markedImage ρ
  let K := coreDomain Γ.val.group
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let P₀ := markedCuspPeripherals hL ρ
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨o,ho,hg,hB,hA,hPlanar,_,_⟩ := planar_marked_core_model_exact S L hL ρ l
  let hi := FGCore.core_invariant Γ.val.group l
  let hclosed := coreDomain_closed Γ.val.group
  let hconv := coreDomain_convex Γ.val.group
  let E := wallEvenSL l.group K o ho
  let := wallEvenSL_discrete l.group K hi hclosed hconv hg o ho
  let := wallEvenSL_free l.group K hi hclosed hconv hg o ho
  let F := seamClasses l.group K hi hclosed hconv hg o ho hB
  let hAE := CoreCatalogue.even_finite_area l.group K hi hclosed hconv hg o ho hA
  obtain ⟨x,y,c,P,hy,hTrace,_,_,_,_,⟨hx,hRoot⟩,hxS,hyS,hSep,hIn,hSimpleSL,hArea⟩ :=
    actual_one_cuff_positive_away_model_geometry l C R hb j γ hs hInt hPos
  let d := promotePrimitiveClass l.group K hi hclosed hconv hg o ho c
  let F' := insert d F
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  obtain ⟨hLen,hCur⟩ := C.marked_axis_class_length_trace B.curves a
  rw [hClass] at hLen hCur
  let e := liftHomeomorph Γ l
  have he (z : ℍ) : e (slProjection l.group z) = projection Γ z := rfl
  have hInterior : Classes.trace l.group c ⊆ interior (imageDomain l.group K) := by
    intro q hq
    rw [hTrace,axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates] at hq
    obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hq
    have hP : C.point (markedAxisCorePoint a t) ∈ intrinsicInterior B := by
      apply hInt
      rw [hCur]
      exact mem_image_of_mem C.point (mem_range_self t)
    rw [←C.image_marked_core_interior] at hP
    obtain ⟨q,⟨w,hw,hW⟩,hQ⟩ := hP
    have hq : q = markedAxisCorePoint a t := C.point.injective hQ
    rw [hq] at hW
    have heq : slProjection l.group w = slProjection l.group (a.axis t) :=
      e.injective (by rw [he,he]; exact hW)
    rw [←heq,←mem_preimage,preimage_interior l.group K hi]
    exact hw
  obtain ⟨hdF,hSF,hDF⟩ := refined_interior_cut_simple_disjoint l.group K hi hclosed hconv hg o ho hB c hSimpleSL hInterior
  have hCut : cutTrace l.group ({c} : Finset (Classes.Primitive l.group)) = Classes.trace l.group c := by
    ext q
    simp [cutTrace]
  have hxCl : x ∈ closure (interior K) := by
    rw [closure_interior_domain K hclosed hconv o ho]
    exact hx
  obtain ⟨z,hzS,hzI⟩ := mem_closure_iff.mp hxCl _
    (cutComponent_open l.group {c} x) (mem_cutComponent l.group {c} x hxS)
  have hyI : y ∈ interior K := hIn (mem_cutComponent l.group {c} y hyS)
  have hzC : z ∈ cutOpen l.group {c} := cutComponent_subset l.group {c} x hzS
  have hyNot : slProjection l.group y ∉ Classes.trace l.group c := by
    rw [←hCut]
    exact hyS
  have hzNot : slProjection l.group z ∉ Classes.trace l.group c := by
    rw [←hCut]
    exact hzC
  have hyRef := refined_cutComponent_eq_native_inter l.group K hi hclosed hconv hg o ho hB c y hyI hyNot
  have hzRef := refined_cutComponent_eq_native_inter l.group K hi hclosed hconv hg o ho hB c z hzI hzNot
  have hyE : y ∈ cutOpen E F' := cutComponent_subset E F' y
    (hyRef.symm ▸ ⟨hyI,mem_cutComponent l.group {c} y hyS⟩)
  have hzE : z ∈ cutOpen E F' := cutComponent_subset E F' z
    (hzRef.symm ▸ ⟨hzI,mem_cutComponent l.group {c} z hzC⟩)
  have hCore := cutComponent_eq_interior l.group K hi hclosed hconv hg o ho hB
  have hO : o ∈ cutOpen E F := interior_subset_cutOpen l.group K hi hclosed hconv hg o ho hB ho
  have hNe : slProjection E z ∉ ambientComponentImage E F' y := by
    rintro ⟨w,hw,heq⟩
    have hwI : w ∈ interior K ∩ cutComponent l.group {c} y := hyRef ▸ hw
    have hWZ := (double_projection_eq_core l.group K hi hclosed hconv hg o ho
      ⟨w,interior_subset hwI.1⟩ ⟨z,interior_subset hzI⟩).mp heq
    have hComp := ambient_images_eq_of_meet l.group {c} x y hxS
      ⟨slProjection l.group z,⟨z,hzS,rfl⟩,w,hwI.2,hWZ⟩
    apply hSep
    rw [←hComp]
    exact ⟨x,mem_cutComponent l.group {c} x hxS,rfl⟩
  obtain ⟨hZero,_⟩ := insert_single_refinement_two_lifts_genus_zero E hAE F d hdF hSF hDF
    o y z hO hyE hzE (hCore.symm ▸ hyI) (hCore.symm ▸ hzI) hNe hPlanar
  let Q := OriginalBD.borderedGeometry E F' y hyE hAE hSF hDF
  have hG : pieceGroup E F' y = pieceGroup l.group {c} y :=
    refined_pieceGroup_eq_native l.group K hi hclosed hconv hg o ho hB c y hyI hyNot
  have hD : pieceDomain E F' y = pieceDomain l.group {c} y := by
    change closure (cutComponent E F' y) = closure (cutComponent l.group {c} y)
    rw [hyRef,inter_eq_right.mpr hIn]
  have hN : y ∈ CutTree.cutOpen Γ cut := by
    have hT : CutTree.downstairsCut Γ cut = projection Γ '' axisSet (a.deck : PSL2) := by
      rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
      simp only [CutTree.downstairsCut,cut,pslAxisTrace,iUnion_const]
    change projection Γ y ∉ CutTree.downstairsCut Γ cut
    rw [hT]
    exact hy.1
  have hNative : InjOn (markedAxisCorePoint a) (Ico 0 (B.curves.length γ)) :=
    (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
  rw [hLen] at hNative
  have hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) :=
    fun _ hu _ hv heq => hNative hu hv (Subtype.ext heq)
  have hCusps : Q.cusps = cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hN⟩) := by
    change Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass (pieceGroup E F' y)) = _
    rw [hG]
    exact matched_singleton_cusp_count Γ l a c hTrace hSimple P₀ y hN
  have hBd : Q.boundaries = 1 := by
    change Nat.card (ConnectedComponents (boundary (pieceGroup E F' y) (pieceDomain E F' y))) = _
    rw [hG,hD]
    exact separating_singleton_cut_boundary_card l.group c hSimpleSL x y hxS hyS hSep
  let root := curveParam B (R.curve j) 0
  let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
  have hAreaQ : Q.surface.area univ = B.surface.area U := by
    change canonicalArea (pieceGroup E F' y) (pieceDomain E F' y) univ = _
    calc
      _ = canonicalArea (pieceGroup l.group {c} y) (pieceDomain l.group {c} y) univ :=
        canonical_total_eq_of_same_lift _ _ _ _ hG hD
      _ = slArea l.group (ambientComponentImage l.group {c} y) :=
        (RegionCompletion.canonical_area_interior l.group {c} y hyS).symm
      _ = _ := hArea
  refine ⟨x,y,hN,⟨hx,hRoot⟩,hy,?_⟩
  rw [←hAreaQ,Q.gauss_bonnet,ENNReal.toReal_ofReal (by positivity),←hCusps]
  have hEuler : (Q.negativeEuler : ℝ) + 2 =
      2 * (Q.genus : ℝ) + (Q.cusps : ℝ) + (Q.boundaries : ℝ) := by exact_mod_cast Q.euler_eq
  change Q.genus = 0 at hZero
  rw [hZero,hBd] at hEuler
  norm_num at hEuler
  exact congrArg (fun a : ℝ => 2 * Real.pi * a) (by linarith only [hEuler])

end WP.V5.Local.BorderedSource
