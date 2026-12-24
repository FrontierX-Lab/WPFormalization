import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableFramedPencilSectionRingFiniteType
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerPencilAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicArbitraryBase

/-! The covering pencil of the original canonical powers already gives a
finite type section algebra once eventual native H¹ is available. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j

set_option maxRecDepth 4700 in
set_option maxHeartbeats 5500000 in
-- Select the covering pair on the actual original geometric closed fibre.
/-- Finite type of the original unmarked canonical section algebra, with
its actual affine ground action and its original line power multiplication. -/
theorem actualForgetOnlyMarkCanonicalSectionRing_finiteType_of_generation_and_vanishing
    (hO : iSup O = ⊤)
    (hGen : actualZariskiLineSectionProj_generatedOpen O (u F O A) = ⊤)
    (hH1 : ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
      Subsingleton (actualNativeAffineModuleCohomology (q F)
        (actualZariskiGluedLine O (fun i j => u F O A i j ^ d)) 1)) :
    Algebra.FiniteType R (actualAffineSectionRing (q F) O (u F O A)) := by
  let : IsProper (q F) := F.prestable.proper
  let : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have hPos := (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O (u F O A)).mp hGen
  obtain ⟨J, _, d, hd, s, hCover⟩ :=
    exists_actualZariskiLinePowerSections_finite_common_degree_cover O (u F O A) hPos
  let k := IsLocalRing.ResidueField R
  let K := AlgebraicClosure k
  let r := Spec.algebraMap R k
  let t := Spec.algebraMap k K
  let b := t ≫ r
  let τ : ℂ →+* k := (IsLocalRing.residue R).comp (algebraMap ℂ R)
  let : CharZero K := charZero_of_injective_ringHom ((algebraMap k K).comp τ).injective
  let Y := pullback (q F) b
  let v := pullback.fst (q F) b
  let : IsNoetherian Y := actualPointedPrestableGeometricFibre_isNoetherian F.prestable b
  have ht : t (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint k := Spec_closedPoint
  let _ : IsLocalHom (CommRingCat.ofHom (algebraMap R k)).hom := by
    change IsLocalHom (IsLocalRing.residue R)
    infer_instance
  have hr : r (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := Spec_closedPoint
  have hb : b (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R := by
    change r (t (IsLocalRing.closedPoint K)) = IsLocalRing.closedPoint R
    exact (congrArg r ht).trans hr
  have hPoint : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have hbRange : Set.range b = {IsLocalRing.closedPoint R} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      rw [hPoint.elim y (IsLocalRing.closedPoint K), hb]
    · intro hx
      exact ⟨IsLocalRing.closedPoint K, hb.trans hx.symm⟩
  have hvRange : Set.range v = (q F) ⁻¹' {IsLocalRing.closedPoint R} := by
    change Set.range (pullback.fst (q F) b) = (q F) ⁻¹' {IsLocalRing.closedPoint R}
    rw [Scheme.Pullback.range_fst (q F) b, hbRange]
  have hHere (y : Y) : ∃ a : actualZariskiLinePowerSections O (u F O A) d,
      v y ∈ actualZariskiLinePowerSections_nonvanishing O (u F O A) a := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top (v y))
    exact ⟨s i, hi⟩
  obtain ⟨a, c, hac⟩ :=
    exists_actualZariskiLinePowerSection_coveringPencil_of_geometricClosedFibre
      (K := ℂ) (q F) O (u F O A) v hvRange hd
      (fun i j => (actualOpenFrameTransition O A i j).isUnit)
      (F.prestable.geometricFibres K b).dimension.le hHere
  obtain ⟨n, hn⟩ := hH1
  exact actualPrestableFramedSectionRing_finiteType_of_pencil F.prestable O A hO hd a c hac n hn

end WP.AlgebraicGeometry.MarkedCurves
