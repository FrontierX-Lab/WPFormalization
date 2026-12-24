import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsSideRecognition
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.PantsDictionary
import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.AtImage
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.LiftedPantsRecognition

/-! The original WP catalogue and the native side test refer to the same
one-waist cut, with the whole completion and both original cusp ends. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.PantsCluster WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.RandomGeometry
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.LeafGenerators
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.NativePantsEnds
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut

local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "SLprojEq" => WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff

private theorem lift_hasPantsTopology (Q : BorderedGeometry.{0,0}) (hp : HasPantsTopology Q) :
    HasPantsTopology (IntrinsicULift.liftBordered.{u,v} Q) := by
  obtain ⟨e,he⟩ := hp
  let down := IntrinsicULift.pointEquiv.{u} Q.surface.Point |>.toHomeomorph
  refine ⟨down.trans e,?_⟩
  intro p
  have hb : p ∈ intrinsicBoundary (IntrinsicULift.liftBordered.{u,v} Q) ↔
      p.down ∈ intrinsicBoundary Q := by
    rw [IntrinsicULift.liftBoundarySet]
    simp only [mem_image]
    exact ⟨fun ⟨x,hx,he⟩ => (congrArg ULift.down he) ▸ hx,
      fun h => ⟨p.down,h,rfl⟩⟩
  exact hb.trans (he p.down)

section Source

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (hs : WP.Stable g n) (hg : 1 ≤ g)
  (X : G.Moduli g n (fun _ => 0)) (W : SourceBundle A AC.complete_domain)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "Γ" => W.group g n hs X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

private theorem actual_sourceImage_component {k : ℕ} (o : T.Orbit g n k)
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (z : ℍ)
    (hz : z ∈ cutOpen l.group (cutClasses (B).surface hc (B).curves l (physicalCut A X κ))) :
    ∃ c : Fin (T.cut o).components,
      let Q := (Cuts.cut o X κ hκ).piece c
      sourceImage B hc l (cutClasses (B).surface hc (B).curves l (physicalCut A X κ)) z =
        Q.point '' intrinsicInterior Q.model := by
  let C := Cuts.cut o X κ hκ
  let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
  have hZ := (physicalCutOpen_iff A T AC X κ l z).mp hz
  let c := C.componentEquiv (ConnectedComponents.mk ⟨(B).surface.project z,hZ⟩)
  have hMem : (B).surface.project z ∈ (C.piece c).point '' intrinsicInterior (C.piece c).model := by
    rw [C.image_eq]
    exact ⟨hZ,rfl⟩
  obtain ⟨y,hy,hY⟩ := exists_original_component_native_image A T AC o X κ hκ l C c
  have hzY : (B).surface.project z ∈ sourceImage B hc l F y := hY.symm ▸ hMem
  rw [sourceImage_eq] at hzY
  obtain ⟨x,hx,hxz⟩ := hzY
  have hProj : SLπ l.group x = SLπ l.group z := by
    apply (CoherentLift.sourceIsometry (B).surface hc l).injective
    simpa only [CoherentLift.sourceIsometry_projection] using hxz
  obtain ⟨d,hd⟩ := (SLprojEq l.group x z).mp hProj
  have hx' := cutComponent_subset l.group F y hx
  have h1 := sourceImage_deck B hc l F x hx' d
  rw [hd] at h1
  have h2 : sourceImage B hc l F x = sourceImage B hc l F y := by
    rw [sourceImage_eq,sourceImage_eq,←cutComponent_eq_of_mem l.group F y x hx]
  exact ⟨c,h1.trans (h2.trans hY)⟩

/-- The Borel area-and-cusp test identifies exactly the original two-cusp
side of the decoded actual simple waist. Both implications compare the
whole native completion with the same one-waist original cut. -/
theorem nativeTwoCuspPantsRoot_iff_original_side
    (a : NativeAxialPrimitive Γ) (z : ℍ)
    (hz : z ∉ translatedAxis Γ a.val) (hSimple : hasSimpleWaistTrace Γ a.val)
    (S : ℝ) (hLength : pslWaistLength a.val ≤ S) :
    let p : WaistSideRoot := ⟨((Γ,a.val),z),a.property.1.1,a.property.2,hz⟩
    let γ := originalCurveOfNative AC hs X W l a
    nativeTwoCuspPantsRoot p ↔ ∃ hγ : γ ∈ H.shortPlanar X 2 S,
      let Y := originalMovingPantsPiece AC Cuts hg X S ⟨γ,hγ⟩
      sourceImage B hc l (originalMovingPantsCut AC X S l ⟨γ,hγ⟩) z =
        Y.point '' intrinsicInterior Y.model := by
  let p : WaistSideRoot := ⟨((Γ,a.val),z),a.property.1.1,a.property.2,hz⟩
  let γ := originalCurveOfNative AC hs X W l a
  have hS : H.simple γ := (originalCurveOfNative_simple_iff AC hs X W l a).mpr hSimple
  let κ : Fin 1 → H.Primitive g n X := fun _ => γ
  obtain ⟨o,hκ,_⟩ := T.orbit_partition X κ
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hS)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
  let R := Cuts.cut o X κ hκ
  let F₀ := physicalCut A X κ
  let F := cutClasses (B).surface hc (B).curves l F₀
  let HS₀ := physicalCut_simple A T AC o X κ hκ
  let HD₀ := physicalCut_disjoint A T AC o X κ hκ
  let hSS := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀ HS₀
  let hDD := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀ HD₀
  let hf := source_lift_finite_area (B).surface hc l
  have F₀eq : F₀ = {A.primitiveEquiv g n X γ} := by
    ext c
    constructor
    · intro h
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_singleton_self _
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hF : F = rootedOriginalCut p l a.property.1 := by
    change cutClasses (B).surface hc (B).curves l F₀ = _
    rw [F₀eq,cutClasses,Finset.map_singleton,Equiv.toEmbedding_apply,rootedOriginalCut]
    exact congrArg (fun c : Classes.Primitive l.group => ({c} : Finset (Classes.Primitive l.group))) (originalCurveOfNative_cut_class AC hs X W l a)
  have hFrame (hγ : γ ∈ H.shortPlanar X 2 S) :
      originalMovingPantsCut AC X S l ⟨γ,hγ⟩ = F := by
    change _ = cutClasses (B).surface hc (B).curves l F₀
    rw [F₀eq,cutClasses,Finset.map_singleton,Equiv.toEmbedding_apply,originalMovingPantsCut]
  have hZ : z ∈ cutOpen l.group F := hF.symm ▸ rootedOriginalCut_mem_open p l a.property.1
  obtain ⟨j,hImage⟩ := actual_sourceImage_component AC Cuts X l o κ hκ z hZ
  obtain ⟨e⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l j z hZ hImage
  let Q := OriginalBD.borderedGeometry l.group F z hZ hf hSS hDD
  have hCast (D : Finset (Classes.Primitive l.group)) (hD : D = rootedOriginalCut p l a.property.1)
      (hzD : z ∈ cutOpen l.group D)
      (hsD : ∀ c ∈ D, InjOn (SLπ l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
      (hdD : ∀ c ∈ D, ∀ d ∈ D, c ≠ d →
        Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) :
      let Q₀ := OriginalBD.borderedGeometry l.group D z hzD hf hsD hdD
      nativeTwoCuspPantsRoot p ↔ HasPantsTopology Q₀ ∧
        Q₀.surface.area univ = ENNReal.ofReal (2 * Real.pi) := by
    subst D
    exact nativeTwoCuspPantsRoot_iff_cut_pants p l a.property.1 hSimple hf
  have hTest : nativeTwoCuspPantsRoot p ↔ HasPantsTopology Q ∧
      Q.surface.area univ = ENNReal.ofReal (2 * Real.pi) := hCast F hF hZ hSS hDD
  change nativeTwoCuspPantsRoot p ↔ _
  constructor
  · intro hp
    have hQ := (hTest.mp hp).1
    have hR : HasPantsTopology (R.piece j).model :=
      (sameImageCompletion_hasPantsTopology_iff e).mp (lift_hasPantsTopology Q hQ)
    let PT := Cuts.pantsType o X κ hκ
    obtain ⟨U,hU,h2⟩ := actual_one_edge_pants_component_planar hg R PT j hR
    have hγ : γ ∈ H.shortPlanar X 2 S := (H.mem_shortPlanar X 2 S γ).mpr
      ⟨(originalCurveOfNative_length AC hs X W l a).trans_le hLength,U,hU,h2⟩
    obtain ⟨j₀,hj₀⟩ := planar_two_cusp_leaf (T.cut o) (T.cut_stable o) 0 U
      ((T.planarSide_iff o X κ hκ hg 0 U).mp hU) h2
    let leaf : Fin 1 → Fin (T.cut o).components := fun _ => j₀
    have hleaf (i : Fin 1) : PantsLeafData (T.cut o) i (leaf i) :=
      (Subsingleton.elim (0 : Fin 1) i) ▸ hj₀
    obtain ⟨i,hi⟩ := actual_pants_component_is_leaf A T AC R PT hg leaf hleaf 0 j hR
    have hJ : PantsLeafData (T.cut o) 0 j := hi.symm ▸ hj₀
    have hEqual := (originalMovingPants_eq_retained_leaf AC Cuts hg X S ⟨γ,hγ⟩
      o κ hκ 0 rfl j hJ).1
    refine ⟨hγ,?_⟩
    rw [hFrame hγ]
    exact hImage.trans hEqual
  · rintro ⟨hγ,hY⟩
    let Y := originalMovingPantsPiece AC Cuts hg X S ⟨γ,hγ⟩
    change sourceImage B hc l (originalMovingPantsCut AC X S l ⟨γ,hγ⟩) z =
      Y.point '' intrinsicInterior Y.model at hY
    have hY' := hY
    rw [hFrame hγ] at hY'
    have hJ := originalMovingPants_leaf_of_eq_interior AC Cuts hg X S ⟨γ,hγ⟩ o hκ j
      (hImage.symm.trans hY')
    have hh := native_pants_whole_dictionary A T AC Cuts o X κ hκ l 0 j hJ z hZ hImage e
    exact hTest.mpr ⟨unlift_hasPantsTopology Q hh.1,hh.2.2.2.2⟩

end Source
end WP.V5.Stage1.LiteralCutTransplant
