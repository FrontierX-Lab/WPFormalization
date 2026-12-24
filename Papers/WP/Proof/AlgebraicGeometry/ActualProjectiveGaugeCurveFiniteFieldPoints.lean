import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveGaugeParameterAction
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantMarkedAutomorphismScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantWeightedProjectivePointBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveDualMatrixGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreAutomorphismRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMatrixGaugeTangentParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePointsFiniteOfZeroTangents

/-! An original marked curve with identity rigidity has only finitely many gauge parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TrivSqZeroExt
open WP.AlgebraicGeometry
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {n : ℕ} (d : ℕ)

private abbrev W := weightedHomogeneousSubmodule K (fun _ : Fin n => d)
local notation "G" => W (K := K) (n := n) d
local instance projectiveGaugeCurveFinitePointsGrading :
    GradedAlgebra G :=
  weightedGradedAlgebra _ _

private abbrev π := gradedProjToCoefficients G
private abbrev Y {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) :=
  pullback (Spec.algebraMap K K[ε]) q
private abbrev r := TrivSqZeroExt.fstHom K K K
private abbrev j₀ := Algebra.ofId K K[ε]
private abbrev ρ : K[ε] →ₐ[K] L[ε] := actualDualNumberCoefficientMap (Algebra.ofId K L)
private abbrev k₀ : L →ₐ[K] L[ε] := IsScalarTower.toAlgHom K L L[ε]

variable {Ω : Type} (M : Ω → ActualInverseMatrixCoordinates K n)

private abbrev D := actualProjectiveGaugeParameterClosure M
private abbrev J := actualRationalParameterClosureIdeal (actualProjectiveGaugeParameterTest M)
private abbrev u {T : Type} [CommRing T] [Algebra K T] (t : D M →ₐ[K] T) :=
  actualProjectiveGaugeParameterMatrix M t

omit [IsAlgClosed K] in
private theorem matrixComparison (p : D M →ₐ[K] K) (x : D M →ₐ[K] K[ε])
    (h : ∀ a, (x a).fst = p a) :
    (u M (j₀.comp p)).val =
      (((u M x).val.1.map (r (K := K))).map (j₀ (K := K)),
        ((u M x).val.2.map (r (K := K))).map (j₀ (K := K))) := by
  have hr : (r (K := K)).comp x = p := AlgHom.ext h
  have hx := actualProjectiveGaugeParameterMatrix_comp M x (r (K := K))
  have hp := actualProjectiveGaugeParameterMatrix_comp M p (j₀ (K := K))
  rw [hr] at hx
  rw [hp, hx]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3400000 in
-- Lift an independently evaluated point of the same closed curve to the actual dual base.
/-- Identity rigidity and the original complete-system chart force the
gauge parameter closure's genuine field-valued points to be finite. -/
theorem finite_actualProjectiveGaugeCurveFieldPoints {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K))
    (i : X ⟶ Proj G) (hi : i ≫ π d = q)
    {κ : Type} (s : κ → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ a, s a ≫ q = 𝟙 _)
    (hRigid : ∀ b : Y q ≅ Y q, b.hom ≫ pullback.fst _ q = pullback.fst _ q →
      actualConstantSchemeFieldTest q (r (K := K)) ≫ b.hom =
        actualConstantSchemeFieldTest q (r (K := K)) →
      (∀ a, actualConstantSchemeSection (D := K[ε]) (s a) (hs a) ≫ b.hom =
        actualConstantSchemeSection (D := K[ε]) (s a) (hs a)) → b.hom = 𝟙 _)
    (a : pullback (Spec.algebraMap K (D M)) q ≅ pullback (Spec.algebraMap K (D M)) q)
    (ha : a.hom ≫ pullback.fst (Spec.algebraMap K (D M)) q = pullback.fst _ _)
    (haMarks : ∀ j, actualConstantSchemeSection (D := D M) (s j) (hs j) ≫ a.hom =
      actualConstantSchemeSection (D := D M) (s j) (hs j))
    (haAction : a.hom ≫ actualConstantSchemeMorphism (D := D M) i hi =
      actualConstantSchemeMorphism (D := D M) i hi ≫
        (actualProjectiveGaugeUniversalAction d M).hom)
    (v : Fin n → L) (hv : LinearIndependent K v) (k : Fin n) (hk : v k ≠ 0) (hd : 0 < d)
    (z : Spec (CommRingCat.of L) ⟶ X) (hz : z ≫ q = Spec.algebraMap K L)
    (hzChart : z ≫ i = actualWeightedProjectiveChartPoint (R := K) d v
      (show IsUnit (aeval v (MvPolynomial.X k)) by rw [aeval_X]; exact isUnit_iff_ne_zero.mpr hk)
      (isWeightedHomogeneous_X K (fun _ : Fin n => d) k) hd)
    (i₀ j : Fin n) (hGauge : ∀ t, (M t).val.1 i₀ j = 1) :
    Finite (D M →ₐ[K] K) := by
  let : Algebra.FiniteType K (D M) := actualProjectiveGaugeParameterClosure_finiteType M
  apply finite_actualAffineFieldPoints_of_zeroTangents
  intro p x hx
  let y := (j₀ (K := K)).comp p
  have hRed : (r (K := K)).comp x = r.comp y := AlgHom.ext hx
  let b (f : D M →ₐ[K] K[ε]) := actualConstantSchemeAutomorphismSpecialization q f a ha
  have hB (f : D M →ₐ[K] K[ε]) : (b f).hom ≫ pullback.fst _ q = pullback.fst _ q :=
    actualConstantSchemeAutomorphismSpecialization_over q f a ha
  have hS (f : D M →ₐ[K] K[ε]) (j : κ) :
      actualConstantSchemeSection (D := K[ε]) (s j) (hs j) ≫ (b f).hom =
        actualConstantSchemeSection (D := K[ε]) (s j) (hs j) :=
    actualConstantSchemeAutomorphismSpecialization_mark q a ha f (s j) (hs j) (haMarks j)
  have hR := actualConstantSchemeAutomorphismSpecialization_fieldReduction q a ha x y r hRed
  have hb : b x = b y := actualMarkedFibreAutomorphism_eq_of_identityRigidity
    (pullback.fst _ q) (actualConstantSchemeFieldTest q (r (K := K)))
    (fun j => actualConstantSchemeSection (D := K[ε]) (s j) (hs j)) hRigid
    (b x) (b y) (hB x) (hB y) hR (hS x) (hS y)
  let T := K[ε]
  let i' := actualConstantSchemeMorphism (D := T) i hi
  let g (f : D M →ₐ[K] T) := actualProjectiveGaugeParameterAction d M f
  have hAct (f : D M →ₐ[K] T) : (b f).hom ≫ i' = i' ≫ (g f).hom :=
    actualConstantSchemeAutomorphismSpecialization_intertwines q a ha (π d) i hi
      (actualProjectiveGaugeUniversalAction d M) haAction f (g f)
      (actualConstantWeightedProjectiveMatrixIso_over (K := K) d
        (u M f).val.1 (u M f).val.2 (u M f).property.1 (u M f).property.2)
      (actualProjectiveGaugeParameterAction_natural d M f)
  have hAmbient : i' ≫ (g x).hom = i' ≫ (g y).hom := by rw [← hAct, ← hAct, hb]
  let : Algebra K[ε] L[ε] := (ρ (K := K) (L := L)).toRingHom.toAlgebra
  let z' := actualConstantSchemeLiftEvaluatedPoint q (ρ (K := K) (L := L)) k₀ z hz
  let e := actualWeightedProjectiveCartesianModel (R := K) (S := T) (fun _ : Fin n => d)
  have hU : IsUnit (aeval (R := K[ε]) (fun l => (inl (v l) : L[ε])) (MvPolynomial.X k)) := by
    rw [aeval_X, TrivSqZeroExt.isUnit_inl_iff]
    exact isUnit_iff_ne_zero.mpr hk
  let pt := actualWeightedProjectiveChartPoint (R := K[ε]) (S := L[ε]) d
    (fun l => (inl (v l) : L[ε])) hU
    (isWeightedHomogeneous_X K[ε] (fun _ : Fin n => d) k) hd
  have hp : z' ≫ i' = pt ≫ e.hom :=
    actualConstantSchemeLiftEvaluatedPoint_projective d q (ρ (K := K) (L := L)) k₀
      i hi z hz v k (isUnit_iff_ne_zero.mpr hk) hd hzChart
  let f (t : D M →ₐ[K] T) := actualWeightedProjectiveMatrixIso d
    (u M t).val.1 (u M t).val.2 (u M t).property.1 (u M t).property.2
  have hConj (t : D M →ₐ[K] T) : e.hom ≫ (g t).hom = (f t).hom ≫ e.hom := by
    change e.hom ≫ e.inv ≫ (f t).hom ≫ e.hom = _
    rw [Iso.hom_inv_id_assoc]
  have hpAction : pt ≫ (f x).hom = pt ≫ (f y).hom := by
    apply (cancel_mono e.hom).mp
    calc
      _ = (z' ≫ i') ≫ (g x).hom := by
        rw [Category.assoc, ← hConj, ← Category.assoc, ← hp]
      _ = (z' ≫ i') ≫ (g y).hom := by rw [Category.assoc, hAmbient, ← Category.assoc]
      _ = (pt ≫ (f y).hom) ≫ e.hom := by rw [hp, Category.assoc, hConj, ← Category.assoc]
  have hMat := matrixComparison M p x hx
  have hEntry : (u M x).val.1 i₀ j = 1 := by
    have hUEntry := actualProjectiveGaugeParameterMatrix_gauge M i₀ j hGauge
    have hMap := congrArg (fun w : Matrix (Fin n) (Fin n) T × Matrix (Fin n) (Fin n) T =>
      w.1 i₀ j) (actualProjectiveGaugeParameterMatrix_comp M (AlgHom.id K (D M)) x)
    exact hMap.trans ((congrArg x hUEntry).trans (map_one x))
  have hδ := actualWeightedProjectiveDualMatrixGauge_displacement_of_comparison
    d hd v hv k hk
    (u M x).val.1 (u M x).val.2 (u M y).val.1 (u M y).val.2
    (u M x).property.1 (u M x).property.2 (u M y).property.1 (u M y).property.2
    (congrArg Prod.fst hMat) (congrArg Prod.snd hMat) i₀ j hEntry hpAction
  have hδ₀ (i j : Fin n) : (actualProjectiveGaugeForwardMatrix (J M) x i j).snd = 0 :=
    congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) hδ
  exact actualProjectiveGaugeTangent_eq_const (J M) p x hx hδ₀

end WP.AlgebraicGeometry.MarkedCurves
