import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedPrestableFamily

/-! Component stability of the five-marked two-conic product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {K : Type} [Field K]

open WP.Geometry

private theorem two_points_over (r : K) :
    affinePoint K r ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (Polynomial.aeval r : Polynomial K →ₐ[K] K).toRingHom) ≫
    linePolynomialChart K false) ≫ _ = _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval r).commutes))

/-- A map from the complete line to an affine scheme identifies the two affine points,
even before requiring any compatibility with a ground field. -/
theorem affine_identifies [IsAffine X] (f : projectiveLine K ⟶ X) :
    affinePoint K 0 ≫ f = affinePoint K 1 ≫ f := by
  let : IsProper (lineStructureMorphism K) := lineStructure_proper K
  let : IsReduced (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_reduced K
  let : ConnectedSpace (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_connected K
  have he := actualProperReducedConnected_constants (lineStructureMorphism K)
    (affinePoint K 0) (two_points_over 0)
  let : Epi (GroundSections.constants (lineStructureMorphism K)) :=
    ConcreteCategory.epi_of_surjective _ he.surjective
  have h : (affinePoint K 0).appTop = (affinePoint K 1).appTop := by
    apply (cancel_epi (GroundSections.constants (lineStructureMorphism K))).mp
    rw [GroundSections.constants, Category.assoc, Category.assoc, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, two_points_over, two_points_over]
  apply (cancel_mono X.toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, Scheme.Hom.comp_appTop,
    Scheme.Hom.comp_appTop, h]

/-- A line component in a field fibre cannot be contained in a chart mapping
injectively to an affine scheme. -/
theorem line_not_in_chart {S : Scheme.{0}} (q : X ⟶ S) (y : Spec (CommRingCat.of K) ⟶ S)
    (j : projectiveLine K ⟶ pullback q y) [Mono j] (hj : j ≫ pullback.snd q y =
      lineStructureMorphism K) (d : D ⟶ X) [IsOpenImmersion d] (c : X ⟶ Y) [Mono (d ≫ c)]
    (k : V ⟶ Y) [IsOpenImmersion k] [IsAffine V]
    (hd : Set.range (j ≫ pullback.fst q y) ⊆ Set.range d)
    (hk : Set.range ((j ≫ pullback.fst q y) ≫ c) ⊆ Set.range k) : False := by
  let a := IsOpenImmersion.lift d (j ≫ pullback.fst q y) hd
  let b := IsOpenImmersion.lift k ((j ≫ pullback.fst q y) ≫ c) hk
  have ha : a ≫ d = j ≫ pullback.fst q y := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ k = (j ≫ pullback.fst q y) ≫ c := IsOpenImmersion.lift_fac _ _ _
  have he : affinePoint K 0 ≫ a = affinePoint K 1 ≫ a := by
    apply (cancel_mono (d ≫ c)).mp
    simp only [Category.assoc, ← Category.assoc a d c, ha, ← hb]
    rw [← Category.assoc, affine_identifies b, Category.assoc]
  have hf : affinePoint K 0 = affinePoint K 1 := by
    apply (cancel_mono j).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← ha, ← Category.assoc, he, Category.assoc]
    rw [Category.assoc, Category.assoc, hj, two_points_over, two_points_over]
  exact Set.disjoint_left.mp (zero_one_disjoint K)
    ⟨IsLocalRing.closedPoint K, rfl⟩
    ⟨IsLocalRing.closedPoint K, congrArg (fun t => t (IsLocalRing.closedPoint K)) hf.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
