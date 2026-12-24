import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicSideArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicCore
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenCount
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.ComponentClosure

/-! The original finite side, its closed intrinsic core, and the exact
Fricke-classical area normalization on the same intrinsic group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Stage1.CylinderArea WP.V5.Local.CoreCover
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

private theorem saturated_native_image_area (H : SurfaceGroup) (U : Set ℍ)
    (hMeas : MeasurableSet U)
    (hInvar : ∀ (g : Deck H) ⦃z⦄, z ∈ U → (g : PSL2) • z ∈ U) :
    area H (projection H '' U) = volume (U ∩ dirichletDomain H) := by
  let D := dirichletDomain H
  have hSame : projection H '' (U ∩ D) = projection H '' U := by
    apply Subset.antisymm (image_mono inter_subset_left)
    rintro p ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hEq⟩ := exists_mem_nativeDirichletDomain H z
    obtain ⟨g,hg⟩ := (projection_eq_iff H z w).mp hEq.symm
    have hW : w ∈ U := hg ▸ hInvar g hz
    exact ⟨w,⟨hW,hw⟩,hEq⟩
  rw [← hSame]
  exact native_area_image H (hMeas.inter (measurable_dirichletDomain H))
    (fun _ hx _ hy he => dirichletDomain_injOn H hx.2 hy.2 he)

private theorem closed_waist_lift_invariant (p : WaistSideRoot)
    (g : Deck (waistSideGroup p)) {z : ℍ} (hz : z ∈ closure (waistLiftSide p)) :
    (g : PSL2) • z ∈ closure (waistLiftSide p) := by
  let W := waistLiftSide p
  let C := closure W
  obtain ⟨b, hb, he⟩ : (g : PSL2) ∈ waistSideStabilizer p := g.property
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul (b : PSL2)
  have hW : e '' W = W := hb
  have hC : e '' C = C := by rw [show C = closure W from rfl,e.image_closure,hW]
  have h := hC ▸ mem_image_of_mem e hz
  rw [← he]
  exact h

/-- The original geometric cap has exactly its old open-side area in the
intrinsic quotient. The additional closed lifted frontier has zero area. -/
theorem intrinsic_closed_waist_side_area_eq_original (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1))
    (hPrim : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2) :
    area (waistSideGroup p) (projection (waistSideGroup p) '' closure (waistLiftSide p)) =
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 := by
  let H := waistSideGroup p
  let W := waistLiftSide p
  let C := closure W
  have hInvar := closed_waist_lift_invariant p
  have hSub : C \ W ⊆ translatedAxis p.val.1.1 p.val.1.2 := by
    intro z hz
    by_contra hAxis
    exact hz.2 (closure_connectedComponentIn_inter_subset _ _ ⟨hz.1,hAxis⟩)
  have hNull : volume (C \ W) = 0 := measure_mono_null hSub
    (native_simple_waist_lifts_volume_zero p.val.1.1 l p.val.1.2 hPrim p.property.2.1 hSimple)
  have hAlmost : ∀ᵐ z ∂(volume : Measure ℍ), z ∉ C \ W := by
    rw [ae_iff]
    have he : {z : ℍ | ¬ z ∉ C \ W} = C \ W := by
      ext z
      change (¬ z ∉ C \ W) ↔ z ∈ C \ W
      exact not_not
    rwa [he]
  rw [saturated_native_image_area H C isClosed_closure.measurableSet hInvar,
    waistOpenSideArea_eq_own_stabilizer_transversal p l]
  apply measure_congr
  filter_upwards [hAlmost] with z hz
  change (z ∈ C ∩ dirichletDomain H) = (z ∈ W ∩ dirichletDomain H)
  apply propext
  exact ⟨fun h => ⟨by by_contra hW; exact hz ⟨h.1,hW⟩,h.2⟩,
    fun h => ⟨subset_closure h.1,h.2⟩⟩

/-- The original open-side area is also its exact physical area on the
actual coherent closed SL lift of the intrinsic side. -/
theorem intrinsic_closed_waist_side_SL_area_eq_original (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (lH : SL2Lift (Deck (waistSideGroup p)))
    (hPrim : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2) :
    let H := waistSideGroup p
    letI := CoherentLift.lift_discrete (Deck H) lH
    letI := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
    letI := CoherentLift.lift_free (Deck H) lH
    WP.Geometry.HyperbolicModel.OrbitSurface.area lH.group
      (imageDomain lH.group (closure (waistLiftSide p))) =
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 := by
  dsimp only
  let H := waistSideGroup p
  let C := closure (waistLiftSide p)
  let := CoherentLift.lift_discrete (Deck H) lH
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let := CoherentLift.lift_free (Deck H) lH
  have hInv : Invariant lH.group C := by
    intro a z hz
    change (a : SL(2, ℝ)) • z ∈ C
    rw [← CoherentLift.lift_action (Deck H) lH a z]
    exact closed_waist_lift_invariant p (lH.equivalence a) hz
  let U := imageDomain lH.group C
  let e := liftHomeomorph H lH
  have he : e '' U = projection H '' C := by
    rw [show U = WP.Geometry.HyperbolicModel.OrbitSurface.projection lH.group '' C from rfl, image_image]
    exact congrArg (fun f : ℍ → OrbitSurface H => f '' C) (by
      funext z
      rfl)
  have hM : MeasurePreserving e (WP.Geometry.HyperbolicModel.OrbitSurface.area lH.group)
      (area H) := actual_lift_area_preserving H lH
  have hμ := hM.measure_preimage
    (e.isClosedMap U (imageDomain_closed lH.group C hInv isClosed_closure)).measurableSet.nullMeasurableSet
  rw [preimage_image_eq U e.injective, he] at hμ
  exact hμ.trans (intrinsic_closed_waist_side_area_eq_original p l hPrim hSimple)

/-- The literal attached geodesic of the original finite cap is also its
intrinsic single waist, with the same physical length. -/
theorem actual_finite_separating_waist_core_boundary (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (lH : SL2Lift (Deck (waistSideGroup p)))
    (hPrim : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hSep : waistSeparates p)
    (hFin : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤)
    (hFG : (waistSideGroup p).val.group.FG) (hNC : ¬ IsCyclic (Deck (waistSideGroup p))) :
    let H := waistSideGroup p
    closure (waistLiftSide p) = coreDomain H.val.group ∧
      ∃ b : PSL2, IsPrimitiveIn H.val.group b ∧ IsAxial b ∧ hasSimpleWaistTrace H b ∧
        pslWaistLength b = pslWaistLength p.val.1.2 ∧
        frontier (coreDomain H.val.group) ⊆ translatedAxis H b := by
  dsimp only
  let Γ := p.val.1.1
  let H := waistSideGroup p
  let a := p.val.1.2
  let x := p.val.2
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  let := CoherentLift.lift_discrete (Deck H) lH
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let := CoherentLift.lift_free (Deck H) lH
  obtain ⟨y,hy,hn⟩ := hSep
  have hy' : π y ∉ π '' axisSet a := by
    rintro ⟨w,hw,he⟩
    obtain ⟨b,hb⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group w y).mp he
    exact hy (mem_iUnion.mpr ⟨l.equivalence b,w,hw,
      (CoherentLift.lift_action (Deck Γ) l b w).trans hb⟩)
  have hOther : connectedComponentIn (π '' axisSet a)ᶜ (π x) ≠
      connectedComponentIn (π '' axisSet a)ᶜ (π y) := by
    intro he
    apply hn
    apply (sameWaistSide_iff_original_component Γ l a p.property.1 p.property.2.1 x y).mpr
    rw [he]
    exact mem_connectedComponentIn hy'
  have hf : WP.Geometry.HyperbolicModel.OrbitSurface.area lH.group
      (imageDomain lH.group (closure (waistLiftSide p))) ≠ ⊤ := by
    rw [intrinsic_closed_waist_side_SL_area_eq_original p l lH hPrim hSimple]
    exact hFin
  have hCore := finite_separating_cap_eq_intrinsic_core p l lH hPrim hSimple (π y) hy'
    hOther hFG hNC hf
  obtain ⟨q,hq,_,_,hqPrim,hqSimple,hLen,_,_,hLift,_,_⟩ :=
    native_separating_waist_reconstructed_in_subgroup p l hPrim hSimple (π y) hy' hOther H
      (waistSideStabilizer_le p) le_rfl
  let lq : SL2Lift (Deck q.val.1.1) := hq.symm ▸ lH
  have hPrimQ : IsPrimitiveIn q.val.1.1.val.group q.val.1.2 := hq.symm ▸ hqPrim
  have hSimpleQ : hasSimpleWaistTrace q.val.1.1 q.val.1.2 := hq.symm ▸ hqSimple
  have hFront := (native_waistLift_closed_geometry q lq hPrimQ hSimpleQ).2
  rw [hLift,hCore,hq] at hFront
  exact ⟨hCore,q.val.1.2,hqPrim,q.property.2.1,hqSimple,hLen,hFront⟩

section OriginalFricke

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.ActualCutFibres

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {Hgeo : HyperbolicCurveGeometry.{u,v,w} G} {Ambient : AmbientRealization Hgeo}
  {hc : CompleteAmbient Ambient} {B : SourceBundle Ambient hc}
  {g n : ℕ} {hs : WP.Stable g n} (reference : ClassicalWPTypeSource B g n hs)
  {Z : Set (Fin n)} (σ : Set (TotalModuli reference.referencePeripheral Z))

/-- The original Fricke normalization controls the physical finite side on
the same original embedded group. Its actual core has exactly the same
frontier lifts of the actual waist and the same physical waist length. -/
theorem actual_fricke_screened_cap_area_and_boundary (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (lH : SL2Lift (Deck (waistSideGroup p)))
    (k : ℕ) (d L t : ℝ)
    (hScreen : frickeScreenedSide reference.referencePeripheral Z σ k d L t p) :
    let H := waistSideGroup p
    ¬ IsCyclic (Deck H) ∧
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
        ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) ∧
      ∃ b : PSL2, IsPrimitiveIn H.val.group b ∧ IsAxial b ∧ hasSimpleWaistTrace H b ∧
        pslWaistLength b = pslWaistLength p.val.1.2 ∧
        frontier (coreDomain H.val.group) ⊆ translatedAxis H b := by
  dsimp only
  obtain ⟨hPrim,hSimple,hSep,_,_,hFinite,⟨ρ,_,hρ⟩,_⟩ := hScreen
  let H := waistSideGroup p
  let b : MarkedRepresentation reference.referencePeripheral ρ.val.1.val := ⟨ρ.val.2,ρ.property⟩
  let J := markedImage b
  have hJ : J = H := Subtype.ext hρ
  let S (K : SurfaceGroup) : Prop :=
    K.val.group.FG ∧ ¬ IsCyclic (Deck K) ∧ ∀ lK : SL2Lift (Deck K),
      letI := CoherentLift.lift_discrete (Deck K) lK
      letI := CoherentLift.native_free_of_torsionFree (Deck K) K.property.2
      letI := CoherentLift.lift_free (Deck K) lK
      (WP.Geometry.HyperbolicModel.OrbitSurface.area lK.group
        (imageDomain lK.group (coreDomain K.val.group))).toReal =
        2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)
  have hJcal : S J := by
    obtain ⟨hfg,hnc,hCal⟩ := WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric
      reference ρ.val.1.val b
    refine ⟨hfg,hnc,?_⟩
    intro lK
    let := CoherentLift.lift_discrete (Deck J) lK
    let := CoherentLift.native_free_of_torsionFree (Deck J) J.property.2
    let := CoherentLift.lift_free (Deck J) lK
    have h := (hCal lK).1
    change (canonicalArea lK.group (coreDomain J.val.group) univ).toReal = _ at h
    rw [canonicalArea_univ lK.group (coreDomain J.val.group) (FGCore.core_invariant (Deck J) lK)
      (coreDomain_closed (Deck J))] at h
    exact h
  obtain ⟨hFG,hNC,hCal⟩ : S H := hJ ▸ hJcal
  obtain ⟨hCore,hBorder⟩ := actual_finite_separating_waist_core_boundary p l lH
    hPrim hSimple hSep hFinite hFG hNC
  have hArea := hCal lH
  rw [← hCore, intrinsic_closed_waist_side_SL_area_eq_original p l lH hPrim hSimple] at hArea
  exact ⟨hNC, (ENNReal.ofReal_toReal hFinite).symm.trans (congrArg ENNReal.ofReal hArea),hBorder⟩

end OriginalFricke

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
