import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCechLift
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange

/-! The actual affine-open covering comparison for global ground sections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
private abbrev k := IsLocalRing.ResidueField R

variable {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))}
  {g : Y ⟶ X} (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))))
  (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
  (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e]
  {m : ℕ} (U : Fin m → X.Opens)

private abbrev C := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U
private abbrev D := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor p).obj N)
  (fun i : Fin m => g ⁻¹ᵁ U i)

/-- For a genuine Cartesian residue base change, an actual finite affine
cover provides the term comparisons needed for global section lifting. -/
theorem actualGroundPullbackTopSections_surjective_of_affineOrderedCech [X.IsSeparated]
    (hU : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hFlat : ∀ j, Module.Flat R ((C (q := q) M U).X j))
    (hFinite : ∀ j, Module.Finite R
      ((LinearMap.ker ((C (q := q) M U).d (j + 1) (j + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles (C (q := q) M U) j)))
    (hExact : actualOrderedCechPositiveExact (D (p := p) (g := g) N U)) :
    Function.Surjective (actualGroundPullbackSection q p g H.w M N e ⊤) := by
  apply actualGroundPullbackTopSections_surjective_of_orderedCech q p g H.w M N e U
    hU hFlat hFinite hExact
  intro j
  apply actualGroundPullbackOrderedCechTensor_bijective
  intro s
  apply actualGroundPullbackSectionTensor_bijective_of_affine H M N e
  exact IsAffineOpen.iInf (fun i => hAff (s.val i))

end WP.AlgebraicGeometry.MarkedCurves
