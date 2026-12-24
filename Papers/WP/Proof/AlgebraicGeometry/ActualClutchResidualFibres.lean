import Papers.WP.Proof.AlgebraicGeometry.ActualClutchProperTail

/-! The residual family has nodal fibres, with its attaching section smooth and disjoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open SepTree.Cutting

variable {S X : Scheme.{0}} {g n : ℕ}
    (s : S ⟶ pt ℂ) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) n)
    {p : X ⟶ S} {a : S ⟶ X} {i : X ⟶ D.prestable.curve}
    {j : E.prestable.curve ⟶ D.prestable.curve}
    [IsClosedImmersion i] [IsClosedImmersion j]

include s in
theorem residual_fibres [GeometricallyReduced p] [GeometricallyConnected p]
    (hg : 2 < 2 * g + (n + 1))
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (b : Fin n → (S ⟶ X)) (hb : ∀ t, b t ≫ i = D.prestable.marks t)
    (K : Type) [Field K] (y : pt K ⟶ S) :
    Nonempty (PrestableFieldFibre (pullback.snd p y) g) ∧
      SmoothAt (pullback.snd p y) (sec y ha (IsLocalRing.closedPoint K)) := by
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (s ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsIntegral (pullback E.prestable.projection y) :=
    actualStableOnePointField_isIntegral_overField (cartesianStableFamily E y)
  let _ : IsReduced (pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isReduced D.prestable y
  let _ : ConnectedSpace ↥(pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace D.prestable y
  let _ : IsReduced (pullback p y) := GeometricallyReduced.geometrically_isReduced y _ _
    (IsPullback.of_hasPullback _ _)
  let _ : ConnectedSpace ↥(pullback p y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
  obtain ⟨_,_,hs,hs'⟩ := cover ha (E.prestable.section_eq 0) hi hj h hc y
  exact residual_field (sec_snd y ha) (fibreMap_snd y i hi) (fibreMap_snd y j hj) hs hs'
    (E.prestable.geometricFibres K y) (D.prestable.geometricFibres K y)
    (proper_tail E D hg ha hi hj h hc b hb K y)

include s in
theorem residual_avoids_tail (hg : 2 < 2 * g + (n + 1))
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (b : Fin n → (S ⟶ X)) (hb : ∀ t, b t ≫ i = D.prestable.marks t)
    (t : Fin n) (hm : Set.range (D.prestable.marks t) ⊆ Set.range i) :
    Disjoint (Set.range (D.prestable.marks t)) (Set.range j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ hx
  let K := IsLocalRing.ResidueField (S.presheaf.stalk x)
  let y : pt K ⟶ S := S.fromSpecResidueField x
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (s ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsIntegral (pullback E.prestable.projection y) :=
    actualStableOnePointField_isIntegral_overField (cartesianStableFamily E y)
  let _ : ConnectedSpace ↥(pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace D.prestable y
  obtain ⟨_,_,hs,hs'⟩ := cover ha (E.prestable.section_eq 0) hi hj h hc y
  let d := D.prestable
  let o := IsLocalRing.closedPoint K
  let z := fibreMarks d y t o
  have he : pullback.fst d.projection y z = d.marks t x := by
    change (fibreMarks d y t ≫ pullback.fst d.projection y) o = _
    rw [first_projection, Scheme.Hom.comp_apply]
    exact congrArg (d.marks t) (Scheme.fromSpecResidueField_apply x o)
  have hsm : SmoothAt (pullback.snd d.projection y) z :=
    actualStableMark_smoothAt_overField (cartesianStableFamily D y) t o
  exact residual_avoids hs hs' (E.prestable.geometricFibres K y)
    (d.geometricFibres K y) (proper_tail E D hg ha hi hj h hc b hb K y) z hsm
    (fibreMap_mem_range y i hi z
      (he.symm ▸ hm (Set.mem_range_self x))) (fibreMap_mem_range y j hj z (he.symm ▸ hx))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
