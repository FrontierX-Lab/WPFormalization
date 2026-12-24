import Papers.WP.Proof.AlgebraicGeometry.ActualConicBaseChangeMap

/-! Compatibility of the actual five-point conic model with affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ

open scoped WP.Geometry.ProjectiveZeroFiber

theorem quotient_constant (t : K) :
    BaseChange.affineQuotientMap K R ρ (C (C t)) =
      algebraMap R A (RelativeP1.coefficientMap K R ρ t) := by
  let : Algebra (Polynomial K) R := BaseChange.pointAlgebra K R ρ
  let : Module (Polynomial K) R := (BaseChange.pointAlgebra K R ρ).toModule
  let : SMul (Polynomial K) R := (BaseChange.pointAlgebra K R ρ).toSMul
  exact NodeTensor.toQuotient_constant K R t

/-- The contraction on the central chart only reads the original plane coordinate x. -/
theorem node_absolute :
    affineX K R ρ ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (RelativeP1.coefficientMap K R ρ))) =
    Spec.map (CommRingCat.ofHom (BaseChange.affineQuotientMap K R ρ)) ≫
      Spec.map (CommRingCat.ofHom (C : Polynomial K →+* Polynomial (Polynomial K))) := by
  rw [affineX, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change nodeX K R ρ ((C r).map (RelativeP1.coefficientMap K R ρ)) =
      BaseChange.affineQuotientMap K R ρ (C (C r))
    rw [Polynomial.map_C, quotient_constant]
    exact (Polynomial.aeval _ : Polynomial R →ₐ[R] A).commutes _
  change nodeX K R ρ ((X : Polynomial K).map (RelativeP1.coefficientMap K R ρ)) =
    BaseChange.affineQuotientMap K R ρ (innerX K)
  rw [Polynomial.map_X, nodeX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Polynomial.aeval_X, BaseChange.affineQuotientMap_inner]

theorem centre_absolute (b : Bool) :
    q ≫ morphism K R ρ b ≫ RelativeP1.toLine K R ρ =
    Spec.map (CommRingCat.ofHom (BaseChange.affineQuotientMap K R ρ)) ≫
      Spec.map (CommRingCat.ofHom (C : Polynomial K →+* Polynomial (Polynomial K))) ≫
        NonzeroProjectiveLine.linePolynomialChart K b := by
  rw [← Category.assoc, central_morphism, centre, Category.assoc,
    polynomialChart_original, ← Category.assoc, node_absolute, Category.assoc]


variable (S : Type) [CommRing S] (φ : R →+* S)
    (σ : Polynomial K →+* S) (e : φ.comp ρ = σ)
local notation "Y₁" => BaseChange.Fibre K S σ
local notation "p₁" => BaseChange.structureMorphism K S σ
local notation "q₁" => BaseChange.quotientChart K S σ
local notation "W₁" => BaseChange.polynomialChart K S σ
local notation "H₁" => RelativeP1.polynomialChart K S σ
local notation "L₁" => RelativeP1.Line K S σ
local notation "s" => Spec.map (CommRingCat.ofHom φ)

local notation "κ" => conicChange K R ρ S φ σ e

theorem centre_change (b : Bool) :
    q₁ ≫ κ ≫ morphism K R ρ b ≫ RelativeP1.toLine K R ρ =
    q₁ ≫ morphism K S σ b ≫ RelativeP1.toLine K S σ := by
  have hr : Set.range (q₁ ≫ κ) ⊆ Set.range (q) := by
    change Set.range (q₁ ≫ κ) ⊆ (q).opensRange
    rw [BaseChange.quotientChart_range, BaseChange.chartOpen]
    rintro _ ⟨t, rfl⟩
    change ((q₁ ≫ κ) ≫ BaseChange.toTotal K R ρ) t ∈ ProjectiveSmoothing.standardChart K 2
    rw [Category.assoc, conicChange_total]
    have ht : q₁ t ∈ (q₁).opensRange := ⟨_, rfl⟩
    rw [BaseChange.quotientChart_range] at ht
    exact ht
  let k := IsOpenImmersion.lift (q) (q₁ ≫ κ) hr
  have hk : k ≫ q = q₁ ≫ κ := IsOpenImmersion.lift_fac _ _ _
  have he : k ≫ Spec.map (CommRingCat.ofHom (BaseChange.affineQuotientMap K R ρ)) =
      Spec.map (CommRingCat.ofHom (BaseChange.affineQuotientMap K S σ)) := by
    apply (cancel_mono (ProjectiveZeroFiber.familyZEmbedding K)).mp
    rw [Category.assoc, ← BaseChange.quotientChart_total, ← BaseChange.quotientChart_total,
      ← Category.assoc, hk, Category.assoc, conicChange_total]
  rw [← Category.assoc, ← hk, Category.assoc, centre_absolute, centre_absolute,
    ← Category.assoc, he]

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
