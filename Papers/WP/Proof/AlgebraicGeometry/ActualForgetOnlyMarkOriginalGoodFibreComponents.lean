import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedUnmarkedComponentCanonicalZero
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricNormalizedConductorComparison

/-! The original canonical line has a nonzero section with a rational
zero on every normalized fibre component away from the retained mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev FC := cartesianStableFamily F y
private abbrev C := (FC F y).prestable.curve
private abbrev q := (FC F y).prestable.projection
private abbrev s := (FC F y).prestable.marks
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F
private abbrev f := pullback.fst F.prestable.projection y
private abbrev T := F.prestable.geometricFibres K y

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev ν (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
    actualReducedCurveComponentι (e k)

set_option maxRecDepth 4600 in
set_option maxHeartbeats 7000000 in
-- A second component cannot contain the original smooth marking.
/-- The original canonical line has a genuine rational zero on any
normalized component different from the one carrying the original mark. -/
theorem actualForgetOnlyMarkGeometricCanonical_goodComponent_hasRationalZero
    (hRange : 2 < 2 * g + 1)
    (hMark : ∃ p : Spec (CommRingCat.of K) ⟶ N F y e j, p ≫ ν F y e j = s F y 0)
    (hSmooth : SmoothAt (q F y) (s F y 0 (IsLocalRing.closedPoint K)))
    (k : Fin (n + 1)) (hk : k ≠ j) :
    letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
    letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
    letI : IsProper (q F y) := (T F y).proper
    let h := actualNormalizationComponentι (q F y) e k ≫
       (actualGenericStalkCoproductMap (C F y)).fromNormalization
    let M := (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback (f F y)).obj (L F))
    ∃ (p : Spec (CommRingCat.of K) ⟶ N F y e k) (v : unit (N F y e k) ⟶ M),
      v ≠ 0 ∧ (Scheme.Modules.pullback p).map v = 0 := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  let _ : GeometricallyConnected F.prestable.projection := F.prestable.connected
  let _ : ConnectedSpace (C F y) := GeometricallyConnected.geometrically_connectedSpace _ _ _
    (IsPullback.of_hasPullback F.prestable.projection y)
  let _ : Finite (MarkedFamilyIso (q F y) (q F y) (s F y) (s F y)) := F.stable K y
  let _ : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  let t := IsLocalRing.closedPoint K
  let μ (l : Fin (n + 1)) := Sigma.ι (N F y e) l ≫ actualReducedCurveComponentNormalizationMap e
  have hμ (l : Fin (n + 1)) : μ l = ν F y e l := Sigma.ι_comp_desc _ _
  have hOn (l : Fin (n + 1)) (z : N F y e l) : ν F y e l z ∈ (e l).val := by
    have hRange : Set.range (actualReducedCurveComponentι (e l)) = (e l).val := by
      rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
      rfl
    rw [← hRange]
    exact ⟨actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e l)) z, rfl⟩
  obtain ⟨p, hp⟩ := hMark
  have hj : s F y 0 t ∈ (e j).val := by
    have hp' : ν F y e j (p t) = s F y 0 t :=
      congrArg (fun a : Spec (CommRingCat.of K) ⟶ C F y => a t) hp
    exact hp' ▸ hOn j (p t)
  have hDisjoint (i : Fin 1) : Disjoint (Set.range (μ k)) (Set.range (s F y i)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hkt : s F y 0 t ∈ (e k).val := by
      have hi : i = 0 := by
        apply Fin.ext
        have h := i.isLt
        simp only [Fin.val_zero]
        omega
      have hba : s F y 0 t = ν F y e k a := by
        rw [← hμ, ← hb, hi, show b = t from Subsingleton.elim _ _]
      exact hba.symm ▸ hOn k a
    have ht := actualDistinctCurveComponents_inter_subset_singular (q F y) e k j hk ⟨hkt, hj⟩
    rw [actualNodalSingularι_range] at ht
    exact ht hSmooth
  let _ := actualNormalizedComponent_isSeparated (q F y) e k (T F y).nodal
  obtain ⟨a⟩ :=
    exists_actualNormalizedUnmarkedComponent_canonicalRationalZero (q F y) e (s F y) k
      (FC F y).prestable.section_eq (T F y).nodal (T F y).dimension.le hRange
      (T F y).genus hDisjoint
  obtain ⟨E⟩ := actualStableNormalizedCanonicalConductorComparison (FC F y) e k
  let h := actualNormalizationComponentι (q F y) e k ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  let A₀ := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F y
  let I := (Scheme.Modules.pullback h).mapIso A₀ ≪≫ E
  obtain ⟨u, hu, huz⟩ := exists_actualUnitSection_rationalZero_of_moduleIso I a.point a.value
    a.value_ne_zero a.value_pullback_zero
  exact ⟨a.point, u, hu, huz⟩

end WP.AlgebraicGeometry.MarkedCurves
