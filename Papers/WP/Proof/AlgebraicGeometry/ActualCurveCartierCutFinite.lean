import Papers.WP.Proof.AlgebraicGeometry.ActualCartierCutCycleCover
import Mathlib.Data.ENat.Monoid
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! On a proper curve, actual regular Cartier equations have finite
quotient charts, so their global zero cycle is defined intrinsically. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

universe u v

/-- A regular equation on an affine finite-type curve over a field gives a
finite ground-field algebra, including for an empty chart or a unit equation. -/
theorem actualAffineCurveCartierQuotient_finite (K R : Type u) [Field K] [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] [Ring.KrullDimLE 1 R]
    (t : R) (ht : IsRegular t) : Module.Finite K (R ⧸ Ideal.span {t}) := by
  apply (Module.finite_iff_krullDimLE_zero K (R ⧸ Ideal.span {t})).mpr
  rw [Ring.krullDimLE_iff, Nat.cast_zero]
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  rw [zero_add]
  have hdim : ringKrullDim R ≤ 1 := by
    simpa [Ring.krullDimLE_iff] using (inferInstance : Ring.KrullDimLE 1 R)
  exact (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (isRegular_iff_mem_nonZeroDivisors.mp ht)).trans hdim

variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type v}

private theorem actualCartierCutChart_finite_of_dimension_le_one
    (I : X.IdealSheafData) (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    (U : X.affineOpens) [Ring.KrullDimLE 1 Γ(X, U)] (t : Γ(X, U)) (ht : IsRegular t)
    (h : I.ideal U = Ideal.span {t}) :
    IsFinite (actualIdealSheafChartMap I U _ h ≫ I.subschemeι ≫ p) := by
  let R := Γ(X, U)
  let C := CommRingCat.of K
  let q := U.2.fromSpec ≫ p
  let r : C ⟶ R := (Scheme.ΓSpecIso C).inv ≫ q.appTop ≫ (Scheme.ΓSpecIso R).hom
  let : Algebra K R := r.hom.toAlgebra
  have hq : q = Spec.map r := by
    dsimp only [r]
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← Scheme.isoSpec_Spec_hom,
      Category.assoc, (Scheme.isoSpec_inv_naturality q), Iso.hom_inv_id_assoc]
  have hqft : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (U.2.fromSpec ≫ p))
  have hrft : r.hom.FiniteType := by
    rw [hq, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hqft
    exact hqft
  let : Algebra.FiniteType K R := hrft
  let : Module.Finite K (R ⧸ Ideal.span {t}) := actualAffineCurveCartierQuotient_finite K R t ht
  rw [← Category.assoc, actualIdealSheafChartMap_toAmbient, Category.assoc]
  change IsFinite (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) ≫ q)
  rw [hq, ← Spec.map_comp]
  exact actualAffineFieldMap_isFinite K (R ⧸ Ideal.span {t})

/-- A proper scheme with dimension-at-most-one affine charts and actual regular
Cartier equations has a finite global Cartier cut over the ground field. -/
theorem actualCurveCartierCut_finite (I : X.IdealSheafData)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (U : ι → X.affineOpens)
    (hdim : ∀ a, Ring.KrullDimLE 1 Γ(X, U a))
    (t : ∀ a, Γ(X, U a)) (ht : ∀ a, IsRegular (t a))
    (h : ∀ a, I.ideal (U a) = Ideal.span {t a})
    (hU : ∀ x : X, ∃ a, x ∈ (U a).1) : IsFinite (I.subschemeι ≫ p) := by
  apply actualCartierCut_finite_of_chart_finite I p U t h hU
  intro a
  let : Ring.KrullDimLE 1 Γ(X, U a) := hdim a
  exact actualCartierCutChart_finite_of_dimension_le_one I p (U a) (t a) (ht a) (h a)


/-- Finite morphisms to the spectrum of a field are flat over that field. -/
theorem actualFiniteOverField_flat {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of K))
    [IsFinite f] : Flat f := by
  let : IsAffine Z := isAffine_of_isAffineHom f
  let R := Γ(Z, ⊤)
  let r : CommRingCat.of K ⟶ R := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K R := r.hom.toAlgebra
  have h : Z.isoSpec.inv ≫ f = actualAffineFieldMap K R := by
    rw [← Scheme.isoSpec_inv_naturality f, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hf : Flat (Z.isoSpec.inv ≫ f) := by
    rw [h, actualAffineFieldMap, Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Flat) Z.isoSpec.inv f).mp hf

/-- The actual intersection zero cycle for a regular effective Cartier cut on
a proper curve, constructed from the given affine equations. -/
def actualCurveCartierCutCycle (I : X.IdealSheafData)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (U : ι → X.affineOpens)
    (hdim : ∀ a, Ring.KrullDimLE 1 Γ(X, U a))
    (t : ∀ a, Γ(X, U a)) (ht : ∀ a, IsRegular (t a))
    (h : ∀ a, I.ideal (U a) = Ideal.span {t a})
    (hU : ∀ x : X, ∃ a, x ∈ (U a).1) : AlgebraicCycle X ℤ :=
  letI : IsFinite (I.subschemeι ≫ p) := actualCurveCartierCut_finite I p U hdim t ht h hU
  actualCartierCutCycleFromCharts I p U t h hU

/-- The degree of the Cartier intersection cycle is the exact ground-field
rank of its actual zero subscheme. -/
theorem actualCurveCartierCutCycle_degree (I : X.IdealSheafData)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (U : ι → X.affineOpens)
    (hdim : ∀ a, Ring.KrullDimLE 1 Γ(X, U a))
    (t : ∀ a, Γ(X, U a)) (ht : ∀ a, IsRegular (t a))
    (h : ∀ a, I.ideal (U a) = Ideal.span {t a}) (hU : ∀ x : X, ∃ a, x ∈ (U a).1)
    (y : Spec (CommRingCat.of K)) :
    actualProperCycleDegree p (actualCurveCartierCutCycle I p U hdim t ht h hU) =
      ((I.subschemeι ≫ p).finrank y : ℤ) := by
  let : IsFinite (I.subschemeι ≫ p) := actualCurveCartierCut_finite I p U hdim t ht h hU
  let : Flat (I.subschemeι ≫ p) := actualFiniteOverField_flat (I.subschemeι ≫ p)
  rw [actualCurveCartierCutCycle, actualCartierCutCycleFromCharts_eq_pushforward,
    actualFiniteClosedSubschemeCycle_degree]

end WP.AlgebraicGeometry
