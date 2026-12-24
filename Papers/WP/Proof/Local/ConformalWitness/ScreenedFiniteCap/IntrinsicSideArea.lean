import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedWaistLift
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! The original physical area of a waist side can be computed in the
actual same lifted side, using the Dirichlet transversal of its own
stabilizer. Thus restricting the ambient deck group does not change it. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Stage1.NativeQuotient

private theorem waistLiftSide_measurableSet (p : WaistSideRoot) :
    MeasurableSet (waistLiftSide p) := by
  have h : {y | clearWaistChord p.val.1.1 p.val.1.2 p.val.2 y} = waistLiftSide p :=
    Set.ext (clearWaistChord_iff_lift_component p.val.1.1 p.val.1.2 p.property.2.1 p.val.2)
  rw [← h]
  exact measurableSet_clearWaistChord.preimage
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private theorem side_deck_smul_mem_lift (p : WaistSideRoot) (a : Deck (waistSideGroup p))
    {x : ℍ} (hx : x ∈ waistLiftSide p) : (a : PSL2) • x ∈ waistLiftSide p := by
  obtain ⟨b, hb, he⟩ : (a : PSL2) ∈ waistSideStabilizer p := a.property
  have hb' : b • waistLiftSide p = waistLiftSide p := hb
  rw [← he, ← hb']
  exact ⟨x, hx, rfl⟩

private theorem ambient_deck_mem_side_of_lift_mem (p : WaistSideRoot) (a : Deck p.val.1.1)
    (x : ℍ) (hx : x ∈ waistLiftSide p) (ha : (a : PSL2) • x ∈ waistLiftSide p) :
    (a : PSL2) ∈ (waistSideGroup p).val.group := by
  let Γ := p.val.1.1
  let W := (translatedAxis Γ p.val.1.2)ᶜ
  let F : ℍ ≃ₜ ℍ := Homeomorph.smul (a : PSL2)
  have he : F '' W = W := by
    change F '' (translatedAxis Γ p.val.1.2)ᶜ = _
    rw [F.image_compl]
    exact congrArg Set.compl (translatedAxis_image_eq Γ p.val.1.2 a)
  have hp : p.val.2 ∈ W := p.property.2.2
  have hm := F.image_connectedComponentIn hp
  change F '' waistLiftSide p = connectedComponentIn (F '' W) (F p.val.2) at hm
  rw [he] at hm
  have hx' : F x ∈ connectedComponentIn W (F p.val.2) :=
    hm ▸ mem_image_of_mem F hx
  have hY : connectedComponentIn W (F x) = waistLiftSide p := (connectedComponentIn_eq ha).symm
  have hZ : connectedComponentIn W (F x) = connectedComponentIn W (F p.val.2) :=
    (connectedComponentIn_eq hx').symm
  change (a : PSL2) ∈ waistSideStabilizer p
  refine ⟨a, ?_, rfl⟩
  change F '' waistLiftSide p = waistLiftSide p
  exact hm.trans (hZ.symm.trans hY)

/-- The original open side has exactly the area of its literal lift in
its own true stabilizer's Dirichlet region. Finite area is not assumed. -/
theorem waistOpenSideArea_eq_own_stabilizer_transversal (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) :
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      (volume : Measure ℍ) (waistLiftSide p ∩ dirichletDomain (waistSideGroup p)) := by
  let Γ := p.val.1.1
  let W := waistLiftSide p
  let H := waistSideGroup p
  let V := W ∩ dirichletDomain H
  have hV : MeasurableSet V := (waistLiftSide_measurableSet p).inter (measurable_dirichletDomain H)
  have hInj : InjOn (projection Γ) V := by
    intro x hx y hy he
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ x y).mp he
    have hxy : (a : PSL2) • x = y := ha
    have hH : (a : PSL2) ∈ H.val.group := ambient_deck_mem_side_of_lift_mem p a x hx.1 (hxy ▸ hy.1)
    exact dirichletDomain_injOn H hx.2 hy.2 ((projection_eq_iff H x y).mpr ⟨⟨a.val, hH⟩, ha⟩)
  have hIff (z : ℍ) := sameWaistSide_iff_native_component Γ l p.val.1.2 p.property.1
    p.property.2.1 p.val.2 z
  have hImage : projection Γ '' V = waistOpenSide Γ p.val.1.2 p.val.2 := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      apply (hIff x).mp
      refine ⟨1, Γ.val.group.one_mem, ?_⟩
      rw [one_smul, clearWaistChord_iff_lift_component _ _ p.property.2.1]
      exact hx.1
    · intro hq
      obtain ⟨z, rfl⟩ := projection_surjective Γ q
      obtain ⟨b, hb, hC⟩ := (hIff z).mpr hq
      have hZ : b • z ∈ W :=
        (clearWaistChord_iff_lift_component _ _ p.property.2.1 _ _).mp hC
      let lH := waistSideInheritedLift p l
      obtain ⟨y, hY, he⟩ := exists_mem_dirichletDomain H lH (b • z)
      obtain ⟨a, ha⟩ := (projection_eq_iff H _ _).mp he.symm
      have ha' : (a : PSL2) • (b • z) = y := ha
      have hyW : y ∈ W := ha' ▸ side_deck_smul_mem_lift p a hZ
      refine ⟨y, ⟨hyW, hY⟩, ?_⟩
      have hB : projection Γ (b • z) = projection Γ z := projection_smul Γ ⟨b, hb⟩ z
      have hA : projection Γ ((a : PSL2) • (b • z)) = projection Γ (b • z) :=
        projection_smul Γ ⟨a.val, waistSideStabilizer_le p a.property⟩ (b • z)
      exact ha' ▸ hA.trans hB
  rw [waistOpenSideArea_eq_area Γ l _ p.property.1 p.property.2.1, ← hImage]
  exact area_image Γ l hV hInj

theorem measurableSet_waistLiftSide (p : WaistSideRoot) : MeasurableSet (waistLiftSide p) :=
  waistLiftSide_measurableSet p

/-- Any invariant measurable portion of the open physical side has
exactly the same area in the ambient and intrinsic native quotients. -/
theorem area_native_waist_subfibre_eq (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (U : Set ℍ) (hU : MeasurableSet U)
    (hInside : U ⊆ waistLiftSide p)
    (hInv : ∀ (a : Deck (waistSideGroup p)) ⦃x⦄, x ∈ U → (a : PSL2) • x ∈ U) :
    area p.val.1.1 (projection p.val.1.1 '' U) =
      area (waistSideGroup p) (projection (waistSideGroup p) '' U) := by
  let Γ := p.val.1.1
  let H := waistSideGroup p
  let lH := waistSideInheritedLift p l
  let V := U ∩ dirichletDomain H
  have hV : MeasurableSet V := hU.inter (measurable_dirichletDomain H)
  have hRepresentative (x : ℍ) (hx : x ∈ U) :
      ∃ y ∈ V, projection H y = projection H x ∧ projection Γ y = projection Γ x := by
    obtain ⟨y,hy,hEq⟩ := exists_mem_dirichletDomain H lH x
    obtain ⟨a,ha⟩ := (projection_eq_iff H x y).mp hEq.symm
    have hxy : (a : PSL2) • x = y := ha
    exact ⟨y,⟨hxy ▸ hInv a hx,hy⟩,hEq,
      hxy ▸ projection_smul Γ ⟨a.val,waistSideStabilizer_le p a.property⟩ x⟩
  have hImage (K : SurfaceGroup) (hK : K = Γ ∨ K = H) : projection K '' V = projection K '' U := by
    refine Subset.antisymm (image_mono inter_subset_left) ?_
    rintro q ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hH,hΓ⟩ := hRepresentative x hx
    rcases hK with rfl | rfl
    · exact ⟨y,hy,hΓ⟩
    · exact ⟨y,hy,hH⟩
  have hInjΓ : InjOn (projection Γ) V := by
    intro x hx y hy he
    obtain ⟨a,ha⟩ := (projection_eq_iff Γ x y).mp he
    have hxy : (a : PSL2) • x = y := ha
    have hH : (a : PSL2) ∈ H.val.group :=
      ambient_deck_mem_side_of_lift_mem p a x (hInside hx.1) (hxy ▸ hInside hy.1)
    exact dirichletDomain_injOn H hx.2 hy.2 ((projection_eq_iff H x y).mpr ⟨⟨a.val,hH⟩,ha⟩)
  have hInjH : InjOn (projection H) V :=
    fun _ hx _ hy he => dirichletDomain_injOn H hx.2 hy.2 he
  change area Γ (projection Γ '' U) = area H (projection H '' U)
  rw [←hImage Γ (Or.inl rfl),←hImage H (Or.inr rfl),
    area_image Γ l hV hInjΓ,area_image H lH hV hInjH]

/-- Equal actual side lifts and equal original stabilizers give the same
physical area even when the two ambient groups differ. -/
theorem waistOpenSideArea_eq_of_shared_side (p q : WaistSideRoot)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck q.val.1.1))
    (hSide : waistLiftSide p = waistLiftSide q) (hGroup : waistSideGroup p = waistSideGroup q) :
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      waistOpenSideArea q.val.1.1 q.val.1.2 q.val.2 := by
  rw [waistOpenSideArea_eq_own_stabilizer_transversal p lΓ,
    waistOpenSideArea_eq_own_stabilizer_transversal q lΔ, hSide, hGroup]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
