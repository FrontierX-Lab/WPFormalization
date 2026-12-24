import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphExactArea
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Geometry.CoherentSL.Restriction
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! Actual area and cusp labels determine the genus of the same cofinite
parent. Each prescribed core area is transported through the restriction
of the given coherent parent lift. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Task2.CriticalMoving.Joint GraphSeam


local instance pslDiscrete (Γ : SurfaceGroup) : DiscreteTopology (Deck Γ) := Γ.property.1

local instance pslFree (Γ : SurfaceGroup) : IsCancelSMul (Deck Γ) ℍ :=
  native_free_of_torsionFree (Deck Γ) Γ.property.2

local instance slDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) : DiscreteTopology l.group :=
  lift_discrete (Deck Γ) l

local instance slFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) : IsCancelSMul l.group ℍ :=
  lift_free (Deck Γ) l

/-- The two core areas refer to the same domain in the actual plane and
its image on the two quotient models. -/
theorem original_convexCoreArea_eq_lift_canonicalArea
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    convexCoreArea Γ = WP.Geometry.HyperbolicModel.ConvexDomain.canonicalArea l.group (coreDomain (Deck Γ)) univ := by
  let C := coreDomain (Deck Γ)
  let e := liftHomeomorph Γ l
  have hInv := FGCore.core_invariant (Deck Γ) l
  have hClosed := WP.Geometry.HyperbolicModel.ConvexDomain.imageDomain_closed l.group C hInv (coreDomain_closed (Deck Γ))
  have hRegion : convexCoreRegion Γ = e '' WP.Geometry.HyperbolicModel.ConvexDomain.imageDomain l.group C := by
    unfold convexCoreRegion WP.Geometry.HyperbolicModel.ConvexDomain.imageDomain
    rw [Set.image_image]; rfl
  have hTarget : IsClosed (convexCoreRegion Γ) := by
    rw [hRegion]
    exact e.isClosedMap _ hClosed
  have hPre : liftForward Γ l ⁻¹' convexCoreRegion Γ = WP.Geometry.HyperbolicModel.ConvexDomain.imageDomain l.group C := by
    change e ⁻¹' convexCoreRegion Γ = _
    rw [hRegion,Set.preimage_image_eq _ e.injective]
  have hArea := (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ l).measure_preimage hTarget.measurableSet.nullMeasurableSet
  rw [hPre] at hArea
  rw [WP.Geometry.HyperbolicModel.ConvexDomain.canonicalArea_univ l.group C hInv (coreDomain_closed (Deck Γ))]
  exact hArea.symm

theorem original_lift_area_univ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ = area Γ univ := by
  have hArea := (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ l).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet)
  simpa only [preimage_univ] using hArea

theorem original_lift_area_ne_top (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val)) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤ :=
  (original_lift_area_univ Γ.val l).trans_ne Γ.property.2

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}

/-- The numerical Fricke area formula evaluated on the literal projected
core of the represented piece. -/
theorem original_marked_convexCoreArea_toReal {g n : ℕ} {hs : Stable g n}
    (T : ClassicalWPTypeSource S g n hs) (L : Fin n → ℝ)
    (ρ : MarkedRepresentation T.referencePeripheral L)
    (l : SL2Lift (Deck (markedImage ρ))) :
    (convexCoreArea (markedImage ρ)).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) := by
  obtain ⟨hFG,hNC,hActual⟩ :=
    WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric T L ρ
  have hArea := (hActual l).1
  rw [FGCore.coreSurface_area] at hArea
  rw [original_convexCoreArea_eq_lift_canonicalArea (markedImage ρ) l]
  exact hArea

namespace PrescribedGraphFrames

variable {n r : ℕ} {D : MulticurveCutData n r}
  {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)} {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : CofiniteSurfaceGroup)

private theorem actual_placed_child_has_inherited_lift
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (l : SL2Lift (Deck Γ.val)) (c : Fin D.components) :
    Nonempty (SL2Lift (Deck (markedImage (ρ c)))) := by
  let K := (F.nativeAlgebra q).group c
  have hIn : K ≤ Deck Γ.val := by
    rw [hDeck]
    exact fun a ha => Subgroup.subset_closure (Or.inl ⟨c,ha⟩)
  have hBack : K.map (MulAut.conj (q c)⁻¹).toMonoidHom = Deck (markedImage (ρ c)) := by
    change ((Deck (markedImage (ρ c))).map (MulAut.conj (q c)).toMonoidHom).map
      (MulAut.conj (q c)⁻¹).toMonoidHom = _
    rw [Subgroup.map_map]
    have hConj : (MulAut.conj (q c)⁻¹).toMonoidHom.comp (MulAut.conj (q c)).toMonoidHom =
        MonoidHom.id PSL2 := by
      apply MonoidHom.ext
      intro a
      change (MulAut.conj ((q c)⁻¹)) ((MulAut.conj (q c)) a) = a
      simp only [MulAut.conj_apply,inv_inv]
      group
    rw [hConj, Subgroup.map_id]
  exact nonempty_conjugate_lift K (Deck (markedImage (ρ c))) (q c)⁻¹ hBack
    (restrictLift l K hIn)

/-- The sewn original area has the familiar genus and cusp normalization,
using the exact graph Euler relation on the original data. -/
theorem original_parent_area_toReal_of_child_atlas
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    (area Γ.val univ).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) := by
  have hChild (c : Fin D.components) :
      (convexCoreArea (markedImage (ρ c))).toReal =
        2 * Real.pi * (2*(D.genus c:ℝ)+(D.boundaryCount c:ℝ)-2) := by
    obtain ⟨lc⟩ := F.actual_placed_child_has_inherited_lift q Γ hDeck l c
    exact original_marked_convexCoreArea_toReal
      (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)) (D.boundaryLengths x.val c) (ρ c) lc
  have hFinite (c : Fin D.components) : convexCoreArea (markedImage (ρ c)) ≠ ⊤ :=
    (ρ c).property.core_finite
  rw [F.original_parent_area_eq_sum_prescribed_core_areas_of_child_atlas q Γ.val hDeck hPaths hAtlas root,
    ENNReal.toReal_sum (fun c _ => hFinite c)]
  simp_rw [hChild]
  rw [←Finset.mul_sum]
  apply congrArg (fun t : ℝ => 2 * Real.pi * t)
  have hBoundary : (∑ c : Fin D.components, (D.boundaryCount c:ℝ)) = (n:ℝ)+2*(r:ℝ) := by
    exact_mod_cast D.sum_boundaryCount
  have hE : (∑ c : Fin D.components, (D.genus c:ℝ))+(r:ℝ)+1 = (g:ℝ)+(D.components:ℝ) := by
    exact_mod_cast hEuler
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hBoundary]
  linarith

theorem original_parent_area_toReal
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    (area Γ.val univ).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) :=
  F.original_parent_area_toReal_of_child_atlas q Γ hDeck hPaths
    (fun c => hAtlas _ _ _ (ρ c)) root l hEuler

/-- The real area of the original parent using the atlas of its prescribed children. -/
theorem original_parent_area_toReal_of_original_children
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (root : Fin D.components) (l : SL2Lift (Deck Γ.val)) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    (area Γ.val univ).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) :=
  F.original_parent_area_toReal_of_child_atlas q Γ hDeck hPaths original_childCuffAtlas
    root l hEuler

/-- The area and cusp count are read on one coherent lift of the actual
parent. Each cusp label is the original physical peripheral class. -/
theorem original_parent_cusp_count_and_lift_area_toReal_of_child_atlas
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) (peripheral : PeripheralSystem Γ.val n) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    Nat.card (ParabolicCuspClass l.group) = n ∧
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) := by
  refine ⟨cusp_count_eq Γ.val l peripheral,?_⟩
  rw [original_lift_area_univ Γ.val l]
  exact F.original_parent_area_toReal_of_child_atlas q Γ hDeck hPaths hAtlas root l hEuler

theorem original_parent_cusp_count_and_lift_area_toReal
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) (peripheral : PeripheralSystem Γ.val n) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    Nat.card (ParabolicCuspClass l.group) = n ∧
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) :=
  F.original_parent_cusp_count_and_lift_area_toReal_of_child_atlas q Γ hDeck hPaths
    (fun c => hAtlas _ _ _ (ρ c)) root l peripheral hEuler

/-- The cusp count and area on the same parent lift using the prescribed children. -/
theorem original_parent_cusp_count_and_lift_area_toReal_of_original_children
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) (peripheral : PeripheralSystem Γ.val n) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    Nat.card (ParabolicCuspClass l.group) = n ∧
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ).toReal = 2 * Real.pi * (2*(g:ℝ)+(n:ℝ)-2) :=
  F.original_parent_cusp_count_and_lift_area_toReal_of_child_atlas q Γ hDeck hPaths
    original_childCuffAtlas root l peripheral hEuler

/-- Actual geometric genus from the hyperbolic core of this same parent. -/
theorem original_parent_geometricGenus_of_child_atlas
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) (peripheral : PeripheralSystem Γ.val n) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    geometricGenus l.group (original_lift_area_ne_top Γ l) = g := by
  let hFinite := original_lift_area_ne_top Γ l
  obtain ⟨hCusps,hArea⟩ := F.original_parent_cusp_count_and_lift_area_toReal_of_child_atlas q Γ
    hDeck hPaths hAtlas root l peripheral hEuler
  rw [geometric_gauss_bonnet l.group hFinite, ENNReal.toReal_ofReal (by positivity)] at hArea
  have hEulerReal := mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0) hArea
  have hCount := negativeEuler_eq l.group hFinite
  change negativeEuler l.group hFinite + 2 =
    2 * geometricGenus l.group hFinite + Nat.card (ParabolicCuspClass l.group) at hCount
  rw [hCusps] at hCount
  have hCountReal : (negativeEuler l.group hFinite:ℝ)+2 =
      2*(geometricGenus l.group hFinite:ℝ)+(n:ℝ) := by exact_mod_cast hCount
  have hGenusReal : (geometricGenus l.group hFinite:ℝ) = (g:ℝ) := by linarith
  exact_mod_cast hGenusReal

theorem original_parent_geometricGenus
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) (peripheral : PeripheralSystem Γ.val n) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    geometricGenus l.group (original_lift_area_ne_top Γ l) = g :=
  F.original_parent_geometricGenus_of_child_atlas q Γ hDeck hPaths
    (fun c => hAtlas _ _ _ (ρ c)) root l peripheral hEuler

/-- The actual genus of the parent using the atlas of its prescribed children. -/
theorem original_parent_geometricGenus_of_original_children
    (hDeck : Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (root : Fin D.components)
    (l : SL2Lift (Deck Γ.val)) (peripheral : PeripheralSystem Γ.val n) {g : ℕ}
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    geometricGenus l.group (original_lift_area_ne_top Γ l) = g :=
  F.original_parent_geometricGenus_of_child_atlas q Γ hDeck hPaths original_childCuffAtlas
    root l peripheral hEuler

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
