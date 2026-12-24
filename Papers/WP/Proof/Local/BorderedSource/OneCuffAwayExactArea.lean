import Papers.WP.Proof.Local.BorderedSource.OneCuffAwayPositivity

/-! The physical away area equals the Gauss–Bonnet count of the original
cusp labels on the specified, actual opposite shore. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Topology MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.FN WP.V5.Local.CuspLabels WP.V5.Local.WPSource
open WP.V5.Local.CutTree
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)

universe u v w

/-- For any chosen shore opposite the inherited cuff of the actual
genus-zero positive slice, its exact original area uses that shore's
original labelled cusp count. No prior positivity premise is required. -/
theorem actual_planar_one_cuff_selected_away_area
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
    let p := markedReferenceDeckEquiv ρ (S.referencePeripheral.generator (Fin.natAdd k (0 : Fin 1)))
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let P₀ := markedCuspPeripherals hL ρ
    let root := curveParam B (R.curve j) 0
    ∀ (c : Vertex Γ cut) (r : CutPoint Γ cut),
      r.val ∈ axisSet (p : PSL2) →
      downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c →
      (B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root)).toReal =
        2 * Real.pi * ((cuspCount Γ cut P₀ c : ℝ) - 1) := by
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let p := markedReferenceDeckEquiv ρ (S.referencePeripheral.generator (Fin.natAdd k (0 : Fin 1)))
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let P₀ := markedCuspPeripherals hL ρ
  let W := projection Γ '' axisSet (a.deck : PSL2)
  have hTrace : downstairsCut Γ cut = W := by
    rw [show W = projection Γ '' axisSet (a.deck : PSL2) from rfl,
      axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    simp only [downstairsCut,cut,pslAxisTrace,iUnion_const]
  intro c r hr hOpp
  have hcFront : r.val ∈ frontier (coreDomain Γ.val.group) := by
    have hLen : 0 < carrierBoundaryLengths k L (Fin.natAdd k (0 : Fin 1)) := by
      simpa only [carrierBoundaryLengths,Fin.append_right] using hL 0
    exact ρ.property.boundary_frontier _ hLen hr
  have hPos := actual_one_cuff_away_area_pos_of_opposite_cuff l C R hb j γ hInt c r hcFront hOpp
  obtain ⟨x,y,hy,hx,hyOpp,hArea⟩ :=
    actual_planar_one_cuff_away_area_cusp_count S L hL ρ l C R hb j γ hs hInt hPos
  obtain ⟨hxD,hxRead⟩ := hx
  obtain ⟨x₀,hx₀,hx₀Read,hNoTrace,hFront,_⟩ :=
    actual_one_cuff_away_area_and_frontier l C R hb j γ hInt
  have hRootEq : projection Γ x₀ = projection Γ x :=
    congrArg Subtype.val (C.point.injective (hx₀Read.trans hxRead.symm))
  have hxCut : x ∈ cutOpen Γ cut := by
    change projection Γ x ∉ downstairsCut Γ cut
    rwa [hTrace,←hRootEq]
  let xCut : CutPoint Γ cut := ⟨x,hxCut⟩
  have hRoot : downstairsComponent Γ cut (ConnectedComponents.mk r) =
      downstairsComponent Γ cut (ConnectedComponents.mk xCut) := by
    apply (downstairs_component_eq_iff_proj_mem cut xCut r).mpr
    change projection Γ r.val ∈ connectedComponentIn (downstairsCut Γ cut)ᶜ (projection Γ x)
    rw [hTrace,←hRootEq]
    exact hFront r.val hcFront
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hPeriod := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hPeriod
  have hNative := (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
  rw [hPeriod] at hNative
  have hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) :=
    fun s hs' t ht' he => hNative hs' ht' (Subtype.ext he)
  have hV := singleton_waist_away_eq_component Γ a hSimple x y
    (hRootEq ▸ hNoTrace) hyOpp.1 hyOpp.2
  obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
  change ConnectedComponents.mk z = c at hz
  have hZOpp : projection Γ z.val ∈ Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x := by
    refine ⟨?_,fun hzRoot => hOpp ?_⟩
    · rw [←hTrace]
      exact z.property
    · have hZ := (downstairs_component_eq_iff_proj_mem cut xCut z).mpr (by
        change projection Γ z.val ∈ connectedComponentIn (downstairsCut Γ cut)ᶜ (projection Γ x)
        rwa [hTrace])
      rw [hRoot,←hz]
      exact hZ.symm
  have hShore : downstairsComponent Γ cut (ConnectedComponents.mk ⟨y,hy⟩) =
      downstairsComponent Γ cut c := by
    rw [←hz]
    symm
    apply (downstairs_component_eq_iff_proj_mem cut ⟨y,hy⟩ z).mpr
    change projection Γ z.val ∈ connectedComponentIn (downstairsCut Γ cut)ᶜ (projection Γ y)
    rw [hTrace]
    change projection Γ z.val ∈ waistOpenSide Γ (a.deck : PSL2) y
    rwa [←hV]
  change _ = 2 * Real.pi * ((cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hy⟩) : ℝ) - 1) at hArea
  have hCusp : cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hy⟩) =
      cuspCount Γ cut P₀ c := by
    unfold cuspCount CuspLabel
    rw [hShore]
  rwa [hCusp] at hArea

/-- Identifying each original label in the chosen shore identifies its
actual cusp count with the cardinality used in the allocation test. -/
theorem cuspCount_eq_finset_card_of_assigned_labels {Γ : SurfaceGroup} {m k : ℕ}
    {cut : Fin m → PSLAxis Γ} (P : PeripheralSystem Γ k) (c : Vertex Γ cut)
    (I : Finset (Fin k))
    (hI : ∀ j : Fin k, j ∈ I ↔
      downstairsComponent Γ cut (cuspVertex Γ cut P j) = downstairsComponent Γ cut c) :
    cuspCount Γ cut P c = I.card := by
  classical
  unfold cuspCount CuspLabel
  let e : {j : Fin k // downstairsComponent Γ cut (cuspVertex Γ cut P j) =
      downstairsComponent Γ cut c} ≃ I := Equiv.subtypeEquivRight (fun j => (hI j).symm)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

end WP.V5.Local.BorderedSource
