import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricScreenData

/-! Transport of the original physical cap side using the actual frame
conjugacy that identifies its primitive waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Local.WordGraphBorel WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.AreaRootedClasses
open WP.V5.Stage1
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking

/-- Transport the whole original side, its area and its intrinsic cusp count
along one full deck isometry, including reflection. The pointwise equivalence
uses the same side as the measured area. -/
theorem actual_cap_side_geometry_isometric
    (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck Δ)) :
    let q := isometricWaistSideRoot p Δ E h
    let J := isometricQuotientHomeomorph h
    let S := waistOpenSide p.val.1.1 p.val.1.2 p.val.2
    let T := waistOpenSide q.val.1.1 q.val.1.2 q.val.2
    J '' S = T ∧
    (∀ y : ℍ, projection p.val.1.1 y ∈ S ↔ projection q.val.1.1 (E y) ∈ T) ∧
    waistOpenSideArea q.val.1.1 q.val.1.2 q.val.2 =
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ∧
    (∀ k : ℕ, hasAtLeastCuspClasses (waistSideGroup q) k ↔
      hasAtLeastCuspClasses (waistSideGroup p) k) ∧
    (waistSeparates q ↔ waistSeparates p) := by
  let J := isometricQuotientHomeomorph h
  let q := isometricWaistSideRoot p Δ E h
  let S := waistOpenSide p.val.1.1 p.val.1.2 p.val.2
  let T := waistOpenSide q.val.1.1 q.val.1.2 q.val.2
  have hImage : J '' S = T := waistOpenSide_isometricWaistSideRoot p Δ E h
  change J '' S = T ∧
      (∀ y : ℍ, projection p.val.1.1 y ∈ S ↔ projection Δ (E y) ∈ T) ∧ _
  refine ⟨hImage, fun y => ?_,
    waistOpenSideArea_isometricWaistSideRoot p Δ E h lΓ lΔ,
    hasAtLeastCuspClasses_isometricDeckConjugacy_iff
      (waistSideGroup_isometricWaistSideRoot p Δ E h),
    waistSeparates_isometricWaistSideRoot p Δ E h⟩
  rw [← hImage, ← isometricQuotientHomeomorph_projection h, J.injective.mem_set_image]

/-- A cap side in the originally sampled frame is transported to the
physical side of its own source primitive. Both the original cusp count
test and the exact open-side area survive using the same lifted root. -/
theorem read_frame_nearby_cap_original
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : FrameBundle Γ) (g : PSL2) (hFrame : f = frameProjection Γ g)
    (R d L : ℝ) (a : PSL2) (hNear : nearbySimpleWaist R d L (readFrameSurface Γ f) a)
    (x : ℍ) (hx : x ∉ translatedAxis (readFrameSurface Γ f) a) :
    let Δ := readFrameSurface Γ f
    let p : WaistSideRoot := ⟨((Δ,a),x),hNear.1.1,hNear.2.1,hx⟩
    let := nativeMetric Γ
    ∃ (hE : IsometricDeckConjugacy Δ Γ (pslToIsometryHom g)) (c : Classes.Primitive l.group),
      let q := isometricWaistSideRoot p Γ (pslToIsometryHom g) hE
      q.val.1.1 = Γ ∧ q.val.2 = g • x ∧
      IsPrimitiveIn Γ.val.group q.val.1.2 ∧ hasSimpleWaistTrace Γ q.val.1.2 ∧
      Classes.trace l.group c = WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' axisSet q.val.1.2 ∧
      InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) ∧
      Classes.length l.group c = pslWaistLength a ∧
      infDist (frameBase Γ f) (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ R ∧
      cuspConjugate Γ q.val.1.2 (l.equivalence ((deckEquiv l.group).symm
        (Classes.representative l.group c).deck) : PSL2) ∧
      (∀ y : ℍ, projection Δ y ∈ waistOpenSide Δ a x ↔
        projection q.val.1.1 (g • y) ∈ waistOpenSide q.val.1.1 q.val.1.2 q.val.2) ∧
      waistOpenSideArea q.val.1.1 q.val.1.2 q.val.2 = waistOpenSideArea Δ a x ∧
      (∀ k : ℕ, hasAtLeastCuspClasses (waistSideGroup q) k ↔
        hasAtLeastCuspClasses (waistSideGroup p) k) ∧
      (waistSeparates q ↔ waistSeparates p) := by
  let Δ := readFrameSurface Γ f
  let p : WaistSideRoot := ⟨((Δ,a),x),hNear.1.1,hNear.2.1,hx⟩
  let := nativeMetric Γ
  obtain ⟨hE,a₀,c,hA,hP,_,hSimple,_,hTrace,hCS,hLength,hRadius,hClass⟩ :=
    read_frame_nearby_waist_original_with_conjugacy Γ l f g hFrame R d L a hNear
  let E := pslToIsometryHom g
  let q := isometricWaistSideRoot p Γ E hE
  have ha : (⟨a,hNear.1.1⟩ : Deck Δ) = a₀ := Subtype.ext hA.symm
  have hB : q.val.1.2 = (isometricDeckEquiv Δ Γ E hE a₀ : PSL2) := by
    change (isometricDeckEquiv Δ Γ E hE ⟨a,hNear.1.1⟩ : PSL2) = _
    rw [ha]
  have hMap : Γ.val.group.map (MulAut.conj g⁻¹).toMonoidHom = Δ.val.group := by
    subst f
    exact reframed_group_map Γ g
  obtain ⟨lΔ⟩ := CoherentLift.nonempty_conjugate_lift Γ.val.group Δ.val.group g⁻¹ hMap l
  obtain ⟨_,hMember,hArea,hCount,hSep⟩ := actual_cap_side_geometry_isometric p Γ E hE lΔ l
  refine ⟨hE,c,rfl,rfl,?_,?_,?_,hCS,hLength,hRadius,?_,hMember,hArea,hCount,hSep⟩
  · rwa [hB]
  · rwa [hB]
  · rwa [hB]
  · rwa [hB]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
