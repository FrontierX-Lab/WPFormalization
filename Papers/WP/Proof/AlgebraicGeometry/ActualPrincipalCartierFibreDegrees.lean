import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteClosedSubschemeCycle
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapDegree
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints

/-! The degrees of the actual zero and pole fibres of a finite flat
map to the original projective line are the same scheme rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- The zero of the ordinary coordinate and the zero of the reciprocal coordinate
are the original zero and infinity sections of the projective line. -/
def actualProjectiveLineCoordinateZero (K : Type) [Field K] (b : Bool) :
    Spec (CommRingCat.of K) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫
    linePolynomialChart K b

theorem actualProjectiveLineCoordinateZero_false :
    actualProjectiveLineCoordinateZero K false =
      WP.Geometry.ProjectiveLineSpecialPoints.affinePoint K 0 :=
  rfl

theorem actualProjectiveLineCoordinateZero_true :
    actualProjectiveLineCoordinateZero K true =
      WP.Geometry.ProjectiveLineSpecialPoints.infinityPoint K :=
  rfl

theorem actualProjectiveLineCoordinateZero_ground (b : Bool) :
    actualProjectiveLineCoordinateZero K b ≫ lineStructureMorphism K = 𝟙 _ := by
  rw [actualProjectiveLineCoordinateZero, Category.assoc, linePolynomialChart_ground,
    ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext x
  exact (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).commutes x

instance actualProjectiveLineCoordinateZero_isClosedImmersion (b : Bool) :
    IsClosedImmersion (actualProjectiveLineCoordinateZero K b) := by
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsClosedImmersion (actualProjectiveLineCoordinateZero K b ≫ lineStructureMorphism K) := by
    rw [actualProjectiveLineCoordinateZero_ground]
    infer_instance
  exact IsClosedImmersion.of_comp (actualProjectiveLineCoordinateZero K b) (lineStructureMorphism K)

private theorem ground_rationalPullback (f : X ⟶ projectiveLine K) (b : Bool) :
    pullback.fst f (actualProjectiveLineCoordinateZero K b) ≫ f ≫ lineStructureMorphism K =
      pullback.snd f (actualProjectiveLineCoordinateZero K b) := by
  rw [← Category.assoc, pullback.condition, Category.assoc,
    actualProjectiveLineCoordinateZero_ground, Category.comp_id]

instance actualProjectiveLineCoordinateFibre_finite (f : X ⟶ projectiveLine K) [IsFinite f]
    (b : Bool) : IsFinite
      (pullback.fst f (actualProjectiveLineCoordinateZero K b) ≫ f ≫ lineStructureMorphism K) := by
  rw [ground_rationalPullback]
  exact MorphismProperty.pullback_snd (P := @IsFinite) f _ inferInstance

/-- The actual zero or pole cycle of the indicated coordinate, pushed from the
scheme-theoretic inverse image of its coordinate zero section. -/
def actualProjectiveLineCoordinateFibreCycle (f : X ⟶ projectiveLine K) [IsFinite f]
    (b : Bool) : AlgebraicCycle X ℤ :=
  letI : IsClosedImmersion (pullback.fst f (actualProjectiveLineCoordinateZero K b)) :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f _ inferInstance
  actualFiniteClosedSubschemeCycle (pullback.fst f (actualProjectiveLineCoordinateZero K b))
    (f ≫ lineStructureMorphism K)

theorem actualProjectiveLineCoordinateFibreCycle_degree
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f] (b : Bool)
    (y : Spec (CommRingCat.of K)) :
    letI : IsProper (lineStructureMorphism K) :=
      WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
    actualProperCycleDegree (f ≫ lineStructureMorphism K)
        (actualProjectiveLineCoordinateFibreCycle f b) =
      (f.finrank (actualProjectiveLineCoordinateZero K b y) : ℤ) := by
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let a := pullback.fst f (actualProjectiveLineCoordinateZero K b)
  let c := pullback.snd f (actualProjectiveLineCoordinateZero K b)
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f _ inferInstance
  let : Flat c := MorphismProperty.pullback_snd (P := @Flat) f _ inferInstance
  have h : a ≫ f ≫ lineStructureMorphism K = c := ground_rationalPullback f b
  let : Flat (a ≫ f ≫ lineStructureMorphism K) := h.symm ▸ (inferInstance : Flat c)
  rw [actualProjectiveLineCoordinateFibreCycle, actualFiniteClosedSubschemeCycle_degree _ _ y,
    h, Scheme.Hom.finrank_pullback_snd]

/-- The actual zero and pole cycles have the same positive degree. This uses the
common rank on the connected target, and retains the original nonreduced fibres. -/
theorem actualPrincipalCartierFibreCycles_equal_positive_degree
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f] [Nonempty X] :
    letI : IsProper (lineStructureMorphism K) :=
      WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
    ∃ d : ℕ, 0 < d ∧
      ∀ b, actualProperCycleDegree (f ≫ lineStructureMorphism K)
        (actualProjectiveLineCoordinateFibreCycle f b) = (d : ℤ) := by
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  obtain ⟨d, hd, hrank, _⟩ := MarkedCurves.exists_actualFiniteFlatProjectiveLine_positiveDegree f
  refine ⟨d, hd, fun b => ?_⟩
  rw [actualProjectiveLineCoordinateFibreCycle_degree f b default, hrank]

/-- On the original whole reduced proper nodal fibre, the existing finite flat
projection has zero and pole cycles of a single positive degree. -/
theorem exists_actualNodalCurve_principalCartierFibreCycles_equal_positive_degree
    [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ (f : X ⟶ projectiveLine K) (hfinite : IsFinite f), Flat f ∧
      f ≫ lineStructureMorphism K = q ∧
      ∃ d : ℕ, 0 < d ∧
        ∀ b, @actualProperCycleDegree _ K _ q F.proper
          (@actualProjectiveLineCoordinateFibreCycle _ _ _ f hfinite b) = (d : ℤ) := by
  obtain ⟨f, hq, hfinite, hflat, d, hd, hrank, _⟩ :=
    MarkedCurves.exists_actualNodalCurve_finiteFlatProjectiveLineMap_positiveDegree q F
  let : IsProper q := F.proper
  let : IsFinite f := hfinite
  let : Flat f := hflat
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  refine ⟨f, hfinite, hflat, hq, d, hd, fun b => ?_⟩
  have hdegree (p p' : X ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper p'] (h : p = p') :
      actualProperCycleDegree p (actualProjectiveLineCoordinateFibreCycle f b) =
        actualProperCycleDegree p' (actualProjectiveLineCoordinateFibreCycle f b) := by
    subst p'
    rfl
  rw [← hdegree _ _ hq, actualProjectiveLineCoordinateFibreCycle_degree f b default, hrank]

end WP.AlgebraicGeometry
