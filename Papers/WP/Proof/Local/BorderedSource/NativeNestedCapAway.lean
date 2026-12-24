import Papers.WP.Proof.Local.BorderedSource.SingletonWaistAway
import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates

/-! A nested physical shore is the actual side away from the inherited
cuff in the closed cap. Its masked mass uses that same shore. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set MeasureTheory Topology
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)

universe u v w

/-- Inside the actual bordered core a simple primitive has only one
component away from the root when a point on that side exists. -/
theorem native_simple_waist_away_eq_other_component
    {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (q v : B.surface.Point)
    (hq : q ∉ B.curves.trace γ) (hv : v ∉ B.curves.trace γ)
    (hOther : v ∉ connectedComponentIn (B.curves.trace γ)ᶜ q) :
    (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ q =
      connectedComponentIn (B.curves.trace γ)ᶜ v := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let W := projection Γ '' axisSet (a.deck : PSL2)
  let T := range (markedAxisCorePoint a)
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans (B.curves.class_representative γ)
  obtain ⟨hLen,hTrace⟩ := C.marked_axis_class_length_trace B.curves a
  rw [hClass] at hLen hTrace
  have hSet : T = Subtype.val ⁻¹' W := by
    dsimp only [T,W]
    rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    ext z
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨a.axis t,mem_range_self t,congrArg Subtype.val ht⟩
    · rintro ⟨_,⟨t,rfl⟩,ht⟩
      exact ⟨t,Subtype.ext ht⟩
  have hMark : InjOn (markedAxisCorePoint a) (Ico 0 a.period) := by
    rw [←hLen]
    exact (C.native_simple_iff_marked B γ).mp hs
  have hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) :=
    fun _ ht _ ht' h => hMark ht ht' (Subtype.ext h)
  have hTop (h : QuotientGeometrySpecification Γ) :
      (inferInstance : TopologicalSpace (OrbitSurface Γ)) =
        (metricSpaceFromSpecification Γ h).toUniformSpace.toTopologicalSpace := by
    rcases h with ⟨hsym,htri,hsep,htop,_,_,_,_⟩
    rfl
  let _ : MetricSpace (OrbitSurface Γ) :=
    (metricSpaceFromSpecification Γ C.geometry).replaceTopology (hTop C.geometry)
  let I : CorePoint Γ ≃ᵢ B.surface.Point := ⟨C.point,C.point_isometry⟩
  let e : CorePoint Γ ≃ₜ B.surface.Point := I.toHomeomorph
  have hImage : e '' T = B.curves.trace γ := hTrace.symm
  have hMap (s : B.surface.Point) (hs' : s ∉ B.curves.trace γ) :
      e '' connectedComponentIn Tᶜ (e.symm s) = connectedComponentIn (B.curves.trace γ)ᶜ s := by
    have hIn : e.symm s ∈ Tᶜ := fun h => hs' (hImage ▸ ⟨e.symm s,h,e.apply_symm_apply s⟩)
    rw [e.image_connectedComponentIn hIn,e.image_compl,hImage,e.apply_symm_apply]
  obtain ⟨x,hx,hX⟩ := (e.symm q).property
  obtain ⟨y,hy,hY⟩ := (e.symm v).property
  have hComp (s : B.surface.Point) (hs' : s ∉ B.curves.trace γ)
      (z : ℍ) (hz : z ∈ coreDomain Γ.val.group)
      (hZ : projection Γ z = (e.symm s).val) :
      projection Γ z ∉ W ∧
      connectedComponentIn Tᶜ (e.symm s) =
        Subtype.val ⁻¹' waistOpenSide Γ (a.deck : PSL2) z := by
    have hz' : projection Γ z ∉ W := by
      intro hw
      apply hs'
      rw [←hImage]
      refine ⟨e.symm s, ?_,e.apply_symm_apply s⟩
      rw [hSet]
      change (e.symm s).val ∈ W
      rwa [←hZ]
    refine ⟨hz',?_⟩
    have hCore : (⟨projection Γ z,⟨z,hz,rfl⟩⟩ : CorePoint Γ) = e.symm s := Subtype.ext hZ
    rw [hSet,←hCore]
    exact relative_core_waist_component Γ l a z hz hz'
  obtain ⟨hxW,hqC⟩ := hComp q hq x hx hX
  obtain ⟨hyW,hvC⟩ := hComp v hv y hy hY
  have hDiff : projection Γ y ∉ waistOpenSide Γ (a.deck : PSL2) x := by
    intro hw
    apply hOther
    rw [←hMap q hq]
    refine ⟨e.symm v,?_,e.apply_symm_apply v⟩
    rw [hqC]
    change (e.symm v).val ∈ waistOpenSide Γ (a.deck : PSL2) x
    rwa [←hY]
  have h := singleton_waist_away_eq_component Γ a hSimple x y hxW hyW hDiff
  have hCoreAway : Tᶜ \ connectedComponentIn Tᶜ (e.symm q) =
      connectedComponentIn Tᶜ (e.symm v) := by
    rw [hqC,hvC,hSet,←preimage_compl,←preimage_sdiff,h]
  have hImageAway := congrArg (fun U : Set (CorePoint Γ) => e '' U) hCoreAway
  rwa [image_sdiff e.injective,e.image_compl,hImage,hMap q hq,hMap v hv] at hImageAway

/-- If a whole ambient shore lies inside the marked closed cap, its
inverse image is exactly the physical cap's side away from the root. -/
theorem native_nested_shore_eq_away_from_cap_root
    {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup} {X : Type w} [TopologicalSpace X]
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (f : B.surface.Point → X)
    (hf : IsEmbedding f) (T : Set X) (hTrace : f ⁻¹' T = B.curves.trace γ)
    (q : B.surface.Point) (hq : f q ∉ T) (y : X) (hy : y ∉ T)
    (hOther : f q ∉ connectedComponentIn Tᶜ y)
    (hShore : connectedComponentIn Tᶜ y ⊆ range f) :
    (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ q =
      f ⁻¹' connectedComponentIn Tᶜ y := by
  let V := connectedComponentIn Tᶜ y
  obtain ⟨z,hz⟩ := hShore (mem_connectedComponentIn hy)
  have hI : f '' (f ⁻¹' V) = V := image_preimage_eq_of_subset hShore
  have hPre : IsPreconnected (f ⁻¹' V) :=
    hf.isInducing.isPreconnected_image.mp (hI.symm ▸ isPreconnected_connectedComponentIn)
  have hV : f ⁻¹' V = connectedComponentIn (B.curves.trace γ)ᶜ z := by
    apply Subset.antisymm
    · apply hPre.subset_connectedComponentIn
      · change f z ∈ V
        rw [hz]
        exact mem_connectedComponentIn hy
      · rw [←hTrace,←preimage_compl]
        exact preimage_mono (connectedComponentIn_subset _ _)
    · let W := connectedComponentIn (B.curves.trace γ)ᶜ z
      have hIm : IsPreconnected (f '' W) :=
        isPreconnected_connectedComponentIn.image _ hf.continuous.continuousOn
      have hzOut : z ∈ (B.curves.trace γ)ᶜ := by
        rw [←hTrace,←preimage_compl]
        change f z ∉ T
        rwa [hz]
      have hY : y ∈ f '' W := ⟨z,mem_connectedComponentIn hzOut,hz⟩
      have hW : f '' W ⊆ Tᶜ := by
        rintro _ ⟨z',hz',rfl⟩
        have hz'' := connectedComponentIn_subset (B.curves.trace γ)ᶜ z hz'
        rw [←hTrace,←preimage_compl] at hz''
        exact hz''
      exact image_subset_iff.mp (hIm.subset_connectedComponentIn hY hW)
  have hq' : q ∉ B.curves.trace γ := by rw [←hTrace]; exact hq
  have hz' : z ∉ B.curves.trace γ := by
    rw [←hTrace]
    change f z ∉ T
    rwa [hz]
  have hqz : q ∉ connectedComponentIn (B.curves.trace γ)ᶜ z := by rwa [←hV]
  have hOther' : z ∉ connectedComponentIn (B.curves.trace γ)ᶜ q := fun h =>
    hqz (connectedComponentIn_eq h ▸ mem_connectedComponentIn hq')
  rw [native_simple_waist_away_eq_other_component l C γ hs q z hq' hz' hOther',←hV]

end WP.V5.Local.BorderedSource
