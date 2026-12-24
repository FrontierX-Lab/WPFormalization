import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyWaistCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeSideReconstruction
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.NativeReframing
import Papers.WP.Proof.Local.FrameRight.SurfaceLaw
import Papers.WP.Proof.Local.Joint.FrameBase

/-! A nearby waist read from an original frame lies in the corresponding
true physical root fibre of the same unrooted WP surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.AreaRootedClasses
open WP.V5.Local.TupleIntegral
open WP.V5.Local.AxisIntersection
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking

theorem reframe_back_deck_conjugacy (Γ : SurfaceGroup) (g : PSL2) :
    IsometricDeckConjugacy (reframedSurface Γ g) Γ (pslToIsometryHom g) := by
  let Δ := reframedSurface Γ g
  have hG : Δ.val.group.map (MulAut.conj g).toMonoidHom = Γ.val.group := by
    have hInv : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
        MonoidHom.id PSL2 := by
      ext a
      change g * (g⁻¹ * a * (g⁻¹)⁻¹) * g⁻¹ = a
      group
    rw [show Δ.val.group = Γ.val.group.map (MulAut.conj g⁻¹).toMonoidHom from
      (reframed_group_map Γ g).symm, Subgroup.map_map, hInv, Subgroup.map_id]
  have hComm : (MulAut.conj (pslToIsometryHom g)).toMonoidHom.comp pslToIsometryHom =
      pslToIsometryHom.comp (MulAut.conj g).toMonoidHom := by
    apply MonoidHom.ext
    intro a
    change pslToIsometryHom g * pslToIsometryHom a * (pslToIsometryHom g)⁻¹ =
      pslToIsometryHom (g * a * g⁻¹)
    rw [map_mul,map_mul,map_inv]
  change (Δ.val.group.map pslToIsometryHom).map (MulAut.conj (pslToIsometryHom g)).toMonoidHom =
    Γ.val.group.map pslToIsometryHom
  rw [Subgroup.map_map,hComm,← Subgroup.map_map,hG]

/-- Read the nearby waist using the actual back-conjugacy of the sampled
frame. Its deck representative and its original primitive class are recorded
together, so the same conjugacy can also transport a side of this waist. -/
theorem read_frame_nearby_waist_original_with_conjugacy
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : FrameBundle Γ) (g : PSL2) (hFrame : f = frameProjection Γ g)
    (R d L : ℝ) (a : PSL2)
    (hNear : nearbySimpleWaist R d L (readFrameSurface Γ f) a) :
    let := nativeMetric Γ
    ∃ (hE : IsometricDeckConjugacy (readFrameSurface Γ f) Γ (pslToIsometryHom g))
        (a₀ : Deck (readFrameSurface Γ f)) (c : Classes.Primitive l.group),
      let b : PSL2 := isometricDeckEquiv (readFrameSurface Γ f) Γ (pslToIsometryHom g) hE a₀
      (a₀ : PSL2) = a ∧
      IsPrimitiveIn Γ.val.group b ∧ IsAxial b ∧ hasSimpleWaistTrace Γ b ∧
      axisSet b = (fun z : ℍ => g • z) '' axisSet a ∧
      Classes.trace l.group c = WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' axisSet b ∧
      InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) ∧
      Classes.length l.group c = pslWaistLength a ∧
      infDist (frameBase Γ f) (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ R ∧
      cuspConjugate Γ b (l.equivalence ((deckEquiv l.group).symm
        (Classes.representative l.group c).deck) : PSL2) := by
  let := nativeMetric Γ
  subst f
  let Δ := reframedSurface Γ g
  let E := pslToIsometryHom g
  let hE := reframe_back_deck_conjugacy Γ g
  change nearbySimpleWaist R d L Δ a at hNear
  obtain ⟨hp,ha,hs,_,z,hz,hzAxis⟩ := hNear
  let a₀ : Deck Δ := ⟨a,hp.1⟩
  let b₀ := isometricDeckEquiv Δ Γ E hE a₀
  let b : PSL2 := b₀
  have hbPrim : IsPrimitiveIn Γ.val.group b := (primitive_isometricDeckEquiv_iff hE a₀).mpr hp
  have hbAx : IsAxial b := (axial_isometricDeckEquiv_iff hE a₀).mpr ha
  have hbSimple : hasSimpleWaistTrace Γ b := (simple_isometricDeckEquiv_iff hE a₀ ha).mpr hs
  obtain ⟨c,hcTrace,hcSimple,hcLen,hcClass⟩ := exists_SL_class_of_native_simple_waist Γ l b hbPrim hbAx hbSimple
  have hbAxis : axisSet b = (fun z : ℍ => g • z) '' axisSet a :=
    axisSet_isometricDeckEquiv hE a₀ ha
  refine ⟨hE,a₀,c,rfl,hbPrim,hbAx,hbSimple,hbAxis,hcTrace,hcSimple,
    hcLen.trans (pslWaistLength_isometricDeckEquiv hE a₀ ha),?_,hcClass⟩
  let y := g • z
  have hy : y ∈ axisSet b := by
    rw [hbAxis]
    exact ⟨z,hzAxis,rfl⟩
  have hyT : projection Γ y ∈ nativeLiftIsometry Γ l '' Classes.trace l.group c := by
    refine ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group y, ?_, ?_⟩
    · rw [hcTrace]
      exact mem_image_of_mem _ hy
    · exact nativeLift_projection Γ l y
  change infDist (projection Γ (g • UpperHalfPlane.I))
    (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ R
  have hr : dist (g • UpperHalfPlane.I) y ≤ R := by
    dsimp only [y]
    rw [(isometry_smul ℍ g).dist_eq,dist_comm]
    exact hz
  apply (infDist_le_dist_of_mem hyT).trans
  rw [← nativeLift_projection Γ l (g • UpperHalfPlane.I), ← nativeLift_projection Γ l y,
    (nativeLiftIsometry Γ l).dist_eq]
  exact (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le l.group _ _).trans hr

/-- A nearby simple waist of the actually read rooted subgroup is an
actual source primitive waist with the same length and a closed radius-R
root fibre in the very same original WP surface. -/
theorem read_frame_nearby_waist_original
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : FrameBundle Γ) (R d L : ℝ) (a : PSL2)
    (hNear : nearbySimpleWaist R d L (readFrameSurface Γ f) a) :
    let := nativeMetric Γ
    ∃ (g b : PSL2) (c : Classes.Primitive l.group),
      f = frameProjection Γ g ∧ IsPrimitiveIn Γ.val.group b ∧ IsAxial b ∧ hasSimpleWaistTrace Γ b ∧
      axisSet b = (fun z : ℍ => g • z) '' axisSet a ∧
      Classes.trace l.group c = WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' axisSet b ∧
      InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) ∧
      Classes.length l.group c = pslWaistLength a ∧
      infDist (frameBase Γ f) (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ R := by
  obtain ⟨g,hf⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection Γ)) f
  obtain ⟨hE,a₀,c,_,hp,ha,hs,hAxis,hTrace,hSimple,hLength,hNear,_⟩ :=
    read_frame_nearby_waist_original_with_conjugacy Γ l f g hf.symm R d L a hNear
  exact ⟨g,isometricDeckEquiv (readFrameSurface Γ f) Γ (pslToIsometryHom g) hE a₀,
    c,hf.symm,hp,ha,hs,hAxis,hTrace,hSimple,hLength,hNear⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
