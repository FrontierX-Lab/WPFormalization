import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodeSmoothBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicDominanceFromAffineTests

/-! The two principal branch opens detect the original node over an
arbitrary coefficient ring. Flat pullback gives the same detection on
the smooth open of a relative étale node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (C : Type) [CommRing C]

private abbrev N (a : C) := NodeTensor.CoordinateRing C a
private abbrev L (a : C) := BranchLocalization a false
private abbrev R (a : C) := BranchLocalization a true

private def branchRingMap (a : C) : N C a →+* L C a × R C a :=
  (algebraMap (N C a) (L C a)).prod (algebraMap (N C a) (R C a))

private theorem coordinateMap_branch_isUnit (a : C) (right : Bool) :
    IsUnit (NodeLaurent.coordinateMap C a right (branchCoordinate a right)) := by
  cases right
  · change IsUnit (NodeLaurent.coordinateMap C a false
        (Ideal.Quotient.mk (NodeTensor.equationIdeal C a) (innerX C)))
    rw [NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_inner]
    exact LaurentPolynomial.isUnit_T 1
  · change IsUnit (NodeLaurent.coordinateMap C a true
        (Ideal.Quotient.mk (NodeTensor.equationIdeal C a) (outerY C)))
    rw [NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_outer]
    exact LaurentPolynomial.isUnit_T 1

private theorem branchRingMap_injective (a : C) : Function.Injective (branchRingMap C a) := by
  intro x y hxy
  have hCoordinate (right : Bool)
      (h : algebraMap (N C a) (BranchLocalization a right) x =
        algebraMap (N C a) (BranchLocalization a right) y) :
      NodeLaurent.coordinateMap C a right x = NodeLaurent.coordinateMap C a right y := by
    let f : BranchLocalization a right →+* LaurentPolynomial C :=
      IsLocalization.Away.lift (g := (NodeLaurent.coordinateMap C a right).toRingHom)
        (branchCoordinate a right) (coordinateMap_branch_isUnit C a right)
    change (NodeLaurent.coordinateMap C a right).toRingHom x =
      (NodeLaurent.coordinateMap C a right).toRingHom y
    simpa only [f, IsLocalization.Away.lift_eq] using congrArg f h
  exact NodeLaurent.coordinate_jointly_injective C a
    (Prod.ext (hCoordinate false (congrArg Prod.fst hxy))
      (hCoordinate true (congrArg Prod.snd hxy)))

/-- The morphism from the disjoint pair of actual branch charts to the original node. -/
def actualNodeBranchCover (a : C) :
    Spec (CommRingCat.of (L C a × R C a)) ⟶ Spec (CommRingCat.of (N C a)) :=
  Spec.map (CommRingCat.ofHom (branchRingMap C a))

/-- The two branches together are schematically dominant over the actual
node even when the smoothing parameter is a zero divisor. -/
theorem actualNodeBranchCover_isSchemeTheoreticallyDominant (a : C) :
    IsSchemeTheoreticallyDominant (actualNodeBranchCover C a) :=
  actualSpecMap_isSchemeTheoreticallyDominant _ (branchRingMap_injective C a)

private theorem branchInclusion_coordinate_notMem (a : C) (right : Bool)
    (w : Spec (CommRingCat.of (BranchLocalization a right))) :
    branchCoordinate a right ∉
      ((Spec.algebraMap (N C a) (BranchLocalization a right)) w).asIdeal := by
  intro hw
  have hu := IsLocalization.Away.algebraMap_isUnit (S := BranchLocalization a right)
    (branchCoordinate a right)
  exact w.isPrime.ne_top (w.asIdeal.eq_top_of_isUnit_mem hw hu)

set_option maxHeartbeats 850000 in
-- Each point of the product spectrum lies on one of the two actual factors.
/-- A point coming from the two branch charts has a nonzero branch
coordinate in its residue field. -/
theorem actualNodeBranchCover_coordinate_notMem (a : C)
    (z : Spec (CommRingCat.of (L C a × R C a))) :
    ∃ right : Bool, branchCoordinate a right ∉ ((actualNodeBranchCover C a) z).asIdeal := by
  let e := PrimeSpectrum.primeSpectrumProd (L C a) (R C a)
  obtain ⟨q, hq⟩ := e.symm.surjective (show PrimeSpectrum (L C a × R C a) from z)
  let v := actualNodeBranchCover C a
  rcases q with q | q
  · let π := Spec.map (CommRingCat.ofHom (RingHom.fst (L C a) (R C a)))
    have hp : π q = z := by
      change PrimeSpectrum.comap (RingHom.fst (L C a) (R C a)) q =
        (show PrimeSpectrum (L C a × R C a) from z)
      simpa only [PrimeSpectrum.primeSpectrumProd_symm_inl, e] using hq
    have he : π ≫ v = Spec.algebraMap (N C a) (L C a) := by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      rfl
    have hv : (Spec.algebraMap (N C a) (L C a)) q = v z := by
      rw [← he, Scheme.Hom.comp_apply, hp]
    exact ⟨false, hv ▸ branchInclusion_coordinate_notMem C a false q⟩
  · let π := Spec.map (CommRingCat.ofHom (RingHom.snd (L C a) (R C a)))
    have hp : π q = z := by
      change PrimeSpectrum.comap (RingHom.snd (L C a) (R C a)) q =
        (show PrimeSpectrum (L C a × R C a) from z)
      simpa only [PrimeSpectrum.primeSpectrumProd_symm_inr, e] using hq
    have he : π ≫ v = Spec.algebraMap (N C a) (R C a) := by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      rfl
    have hv : (Spec.algebraMap (N C a) (R C a)) q = v z := by
      rw [← he, Scheme.Hom.comp_apply, hp]
    exact ⟨true, hv ▸ branchInclusion_coordinate_notMem C a true q⟩

/-- The pullback of the original smooth locus to the genuine relative
node chart is schematically dominant. The flat change of base is the
specified étale chart map, including over nonreduced bases. -/
theorem actualRelativeNodeChart_smoothOpen_isSchemeTheoreticallyDominant
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocallyNoetherian (Spec (CommRingCat.of A))]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFinitePresentation p]
    (D : ActualAffineRelativeNodeChartMaps A C B) (u : Spec (CommRingCat.of B) ⟶ X)
    [Etale u] (hu : u ≫ p = Spec.algebraMap A B) :
    IsSchemeTheoreticallyDominant (u ⁻¹ᵁ p.smoothLocus).ι := by
  let g := Spec.map (CommRingCat.ofHom D.coordinate)
  let v := actualNodeBranchCover C D.smoothing
  let V := u ⁻¹ᵁ p.smoothLocus
  let : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr D.coordinate_etale
  let : QuasiCompact v :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (branchRingMap C D.smoothing))))
  let : IsSchemeTheoreticallyDominant v :=
    actualNodeBranchCover_isSchemeTheoreticallyDominant C D.smoothing
  let f := pullback.snd v g
  let : IsSchemeTheoreticallyDominant f :=
    IsSchemeTheoreticallyDominant.of_isPullback (IsPullback.of_hasPullback v g)
  have hRange : Set.range f ⊆ Set.range V.ι := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨right, hRight⟩ := actualNodeBranchCover_coordinate_notMem C D.smoothing
      (pullback.fst v g t)
    have hPoint : v (pullback.fst v g t) = g (f t) := by
      have h := congrArg (fun (k : pullback v g ⟶ Spec (CommRingCat.of (N C D.smoothing))) => k t)
        (pullback.condition (f := v) (g := g))
      simpa only [Scheme.Hom.comp_apply, f] using h
    rw [hPoint] at hRight
    have hSmooth := actualRelativeNodeChart_branchImage_mem_smoothLocus C p D u hu
      right (f t) hRight
    exact ⟨⟨f t, hSmooth⟩, rfl⟩
  let j := IsOpenImmersion.lift V.ι f hRange
  refine ⟨bot_unique ?_⟩
  rw [← f.ker_eq_bot, ← IsOpenImmersion.lift_fac V.ι f hRange]
  exact j.le_ker_comp V.ι

end WP.AlgebraicGeometry.UniversalSmoothing
