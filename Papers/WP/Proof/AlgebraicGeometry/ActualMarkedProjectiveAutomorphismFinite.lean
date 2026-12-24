import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveGaugeCurveFiniteFieldPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveGaugeCurveAutomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixGaugeAction
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! The original marked automorphisms are finite by the literal normalized projective matrices. -/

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
local instance markedProjectiveAutomorphismGrading :
    GradedAlgebra G :=
  weightedGradedAlgebra _ _

private abbrev π := gradedProjToCoefficients G
private abbrev Y {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) :=
  pullback (Spec.algebraMap K K[ε]) q

private abbrev action (m : ActualInverseMatrixCoordinates K n) :=
  actualWeightedProjectiveMatrixIso d m.val.1 m.val.2 m.property.1 m.property.2

private def gauge (u : Kˣ) (m : ActualInverseMatrixCoordinates K n) :
    ActualInverseMatrixCoordinates K n :=
  ⟨((u : K) • m.val.1, (↑u⁻¹ : K) • m.val.2), by
    constructor
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, m.property.1]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, m.property.2]⟩

omit [IsAlgClosed K] in
private theorem gauge_action (hd : 0 < d) (u : Kˣ) (m : ActualInverseMatrixCoordinates K n) :
    (action d (gauge u m)).hom = (action d m).hom :=
  actualWeightedProjectiveMatrixIso_gauge_hom d hd u m.val.1 m.val.2 (gauge u m).val.2
    m.property.1 m.property.2 (gauge u m).property.1 (gauge u m).property.2

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2450000 in
-- Use the same actual projective complete system, curve and sections in every gauge.
/-- A genuine complete projective system and original tangent rigidity imply
that the original automorphisms preserving the ordered marking are finite. -/
theorem finite_actualMarkedProjectiveAutomorphisms {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsSeparated q]
    (i : X ⟶ Proj G) [IsClosedImmersion i] (hi : i ≫ π d = q)
    (C : X.OpenCover) (A : C.I₀ → Type)
    [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)] [∀ j, Algebra K (A j)]
    (E : ∀ j, C.X j ≅ Spec (CommRingCat.of (A j)))
    (hE : ∀ j, C.f j ≫ q = (E j).hom ≫ Spec.algebraMap K (A j))
    {m : ℕ} (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ j, s j ≫ q = 𝟙 _)
    (hRigid : ∀ b : Y q ≅ Y q, b.hom ≫ pullback.fst _ q = pullback.fst _ q →
      actualConstantSchemeFieldTest q (TrivSqZeroExt.fstHom K K K) ≫ b.hom =
        actualConstantSchemeFieldTest q (TrivSqZeroExt.fstHom K K K) →
      (∀ a, actualConstantSchemeSection (D := K[ε]) (s a) (hs a) ≫ b.hom =
        actualConstantSchemeSection (D := K[ε]) (s a) (hs a)) → b.hom = 𝟙 _)
    (v : Fin n → L) (hv : LinearIndependent K v) (k : Fin n) (hk : v k ≠ 0) (hd : 0 < d)
    (z : Spec (CommRingCat.of L) ⟶ X) (hz : z ≫ q = Spec.algebraMap K L)
    (hzChart : z ≫ i = actualWeightedProjectiveChartPoint (R := K) d v
      (show IsUnit (aeval v (MvPolynomial.X k)) by rw [aeval_X]; exact isUnit_iff_ne_zero.mpr hk)
      (isWeightedHomogeneous_X K (fun _ : Fin n => d) k) hd)
    (hM : ∀ f : MarkedFamilyIso q q s s, ∃ M : ActualInverseMatrixCoordinates K n,
      f.iso.hom ≫ i = i ≫ (action d M).hom) :
    Finite (MarkedFamilyIso q q s s) := by
  classical
  choose M hActs using hM
  let χ := Fin n × Fin n
  let Ω (p : χ) := {f : MarkedFamilyIso q q s s // (M f).val.1 p.1 p.2 ≠ 0}
  have hGauge (p : χ) : Finite (Ω p) := by
    let coeff (f : Ω p) := Units.mk0 ((M f.val).val.1 p.1 p.2) f.property
    let B (f : Ω p) := gauge (coeff f)⁻¹ (M f.val)
    have hPivot (f : Ω p) : (B f).val.1 p.1 p.2 = 1 := by
      change (↑(coeff f)⁻¹ : K) * ((M f.val).val.1 p.1 p.2) = 1
      exact Units.inv_mul (coeff f)
    have hB (f : Ω p) : f.val.iso.hom ≫ i = i ≫ (action d (B f)).hom := by
      rw [gauge_action d hd (coeff f)⁻¹, hActs]
    obtain ⟨a, ha, haAction, haMarks⟩ :=
      exists_actualProjectiveGaugeCurveAutomorphism d B q i hi
        C A E hE s hs (fun f => f.val.iso) (fun f => f.val.marks) hB
    let : Finite (actualProjectiveGaugeParameterClosure B →ₐ[K] K) :=
      finite_actualProjectiveGaugeCurveFieldPoints d B q i hi s hs hRigid a ha haMarks haAction
        v hv k hk hd z hz hzChart p.1 p.2 hPivot
    apply Finite.of_injective (actualProjectiveGaugeParameterClosureTest B)
    intro f g hfg
    have hSame : B f = B g := by
      rw [← actualProjectiveGaugeParameterMatrix_of_test B f,
        ← actualProjectiveGaugeParameterMatrix_of_test B g, hfg]
    apply Subtype.ext
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply (cancel_mono i).mp
    rw [hB, hB, hSame]
  let : ∀ p, Finite (Ω p) := hGauge
  apply Finite.of_surjective (fun p : Sigma Ω => p.2.val)
  intro f
  have hp : ∃ p : χ, (M f).val.1 p.1 p.2 ≠ 0 := by
    by_contra! h
    have h0 : (M f).val.1 = 0 := Matrix.ext fun i j => h (i, j)
    have hh := (M f).property.1
    rw [h0, zero_mul] at hh
    have hc := congrArg (fun N : Matrix (Fin n) (Fin n) K => N k k) hh
    rw [Matrix.zero_apply] at hc
    have hk1 : (1 : Matrix (Fin n) (Fin n) K) k k = 1 := Matrix.one_apply_eq k
    exact zero_ne_one (hc.trans hk1)
  obtain ⟨p, hp⟩ := hp
  exact ⟨⟨p, ⟨f, hp⟩⟩, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
