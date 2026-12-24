import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedPrestable

/-! Nodes and native first cohomology on the geometric fibres of the glued contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

private abbrev X {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :=
  pullback F.prestable.projection y

private abbrev Y {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :=
  pullback (q s F h) y

private abbrev p {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :=
  pullback.snd F.prestable.projection y

private abbrev t {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :=
  pullback.snd (q s F h) y

/-- Enumerate the irreducible components of the actual target, including the
case in which it has only a single component. -/
private theorem targetComponents (T : Scheme.{0}) [IsNoetherian T] [ConnectedSpace ↥T] :
    ∃ d : ℕ, Nonempty (Fin (d + 1) ≃ IrreducibleComponent T) := by
  classical
  let I := IrreducibleComponent T
  let : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let : Fintype I := Fintype.ofFinite I
  let x : T := Classical.choice inferInstance
  have hNonempty : Nonempty I := by
    obtain ⟨z, hz, _⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      {x} isIrreducible_singleton
    exact ⟨⟨z, hz⟩⟩
  let : Nonempty I := hNonempty
  let d := Fintype.card I - 1
  have hd : d + 1 = Fintype.card I := by
    have hc : 0 < Fintype.card I := Fintype.card_pos
    dsimp only [d]
    omega
  exact ⟨d, ⟨(finCongr hd).trans (Fintype.equivFin I).symm⟩⟩

private theorem actualImageFibre_reduced
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) : IsReduced (Y s F h y) := by
  let _ : GeometricallyReduced (q s F h) :=
    (actualForgetOnlyMarkCanonicalGlued_flatReduced s F h).2
  exact GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback (q s F h) y)

private theorem actualImageFibre_proper
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) : IsProper (t s F h y) := by
  let _ : IsProper (q s F h) := actualForgetOnlyMarkCanonicalGlued_proper s F h
  infer_instance

private theorem actualImageFibre_noetherian
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    AlgebraicGeometry.IsNoetherian (Y s F h y) := by
  let _ : IsProper (t s F h y) := actualImageFibre_proper s F h y
  exact {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (t s F h y)
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (t s F h y) }

set_option maxRecDepth 5200 in
set_option maxHeartbeats 7200000 in
-- The rank and node results must be evaluated on the same geometric pullback.
/-- Nodal singularities and the native genus comparison on the original image,
without a choice of local presentation in the statement. -/
theorem actualForgetOnlyMarkCanonicalGlued_geometricFibreInvariants
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    AtWorstNodal (t s F h y) ∧ Module.finrank K (nativeStructureCohomology (t s F h y) 1) =
      Module.finrank K (nativeStructureCohomology (p F y) 1) := by
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (s ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian (X F y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (p F y) := (F.prestable.geometricFibres K y).proper
  let _ : IsReduced (Y s F h y) := actualImageFibre_reduced s F h y
  let _ : AlgebraicGeometry.IsNoetherian (Y s F h y) := actualImageFibre_noetherian s F h y
  let _ : IsProper (t s F h y) := actualImageFibre_proper s F h y
  obtain ⟨hConn, hDim⟩ := actualForgetOnlyMarkCanonicalGlued_geometricFibre s F h K y
  let _ : ConnectedSpace ↥(Y s F h y) := hConn
  obtain ⟨_, ⟨e⟩⟩ :=
    exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  obtain ⟨_, ⟨f⟩⟩ := targetComponents (Y s F h y)
  let B := F.prestable.geometricFibres K y
  obtain ⟨hn, hr, _⟩ := ActualUnmarkedFibreComparison.on_original
    (p F y) (t s F h y) (actualForgetOnlyMarkCanonicalGlued_geometricComparison s F h K y)
    B.nodal B.dimension.le hDim e f
  exact ⟨hn, hr⟩

/-- All algebraically closed fibres of the same contraction have at worst nodes. -/
theorem actualForgetOnlyMarkCanonicalGlued_geometricFibreNodal
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    AtWorstNodal (pullback.snd (q s F h) y) :=
  (actualForgetOnlyMarkCanonicalGlued_geometricFibreInvariants s F h K y).1

end WP.AlgebraicGeometry.MarkedCurves
