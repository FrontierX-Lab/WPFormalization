import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenNativeObstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePoleCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech
import Mathlib.Algebra.Polynomial.Div

/-! Finite-dimensional native H¹ supplies a higher-order pole at an
actual principal closed point on the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private def openGroundRestrict {U V : X.Opens} (h : V ≤ U) :
    letI := actualOpenGroundAlgebra q U
    letI := actualOpenGroundAlgebra q V
    Γ(X, U) →ₐ[K] Γ(X, V) :=
  letI := actualOpenGroundAlgebra q U
  letI := actualOpenGroundAlgebra q V
  { toRingHom := (actualPoleRestrict h).hom
    commutes' := fun r =>
      actualPoleRestrict_comp h le_top (WP.Geometry.GroundSections.constants q r) }

private theorem poleRestrict_isUnit {U V : X.Opens} (t : Γ(X, U)) (h : V ≤ X.basicOpen t) :
    IsUnit (actualPoleRestrict (h.trans (X.basicOpen_le t)) t) := by
  rw [← actualPoleRestrict_comp h (X.basicOpen_le t)]
  exact (X.toRingedSpace.isUnit_res_basicOpen t).map (actualPoleRestrict h).hom

set_option maxHeartbeats 1250000 in
-- Move the genuine field-coefficient relation through the original restriction morphism.
/-- Finite native H¹ produces a section on the complement of the principal
point, with a positive-order pole and invertible leading term. -/
theorem exists_actualPositivePoleEquation [NoetherianSpace X]
    [Module.Finite K (nativeStructureCohomology q 1)]
    (U V : X.Opens) (hCover : U ⊔ V = ⊤) (t : Γ(X, U)) (hBasic : X.basicOpen t = U ⊓ V) :
    ∃ (d : ℕ) (_ : 0 < d) (a : Γ(X, U)) (f : Γ(X, V)),
      (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) ^ d *
        actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) f =
          actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * a) := by
  let O : Bool → X.Opens := fun b => if b then V else U
  have hCov : iSup O = ⊤ := by rw [iSup_bool_eq]; simpa [O, sup_comm] using hCover
  let W := U ⊓ V
  let : Algebra K Γ(X, W) := actualOpenGroundAlgebra q W
  let : Algebra K Γ(X, U) := actualOpenGroundAlgebra q U
  obtain ⟨l,hl⟩ := exists_actualTwoOpenNativeObstruction q O hCov
  let r : Γ(X, U) →ₐ[K] Γ(X, W) := openGroundRestrict q inf_le_left
  let s : Γ(X, V) →+* Γ(X, W) := (actualPoleRestrict inf_le_right).hom
  let tW := r t
  have htW : IsUnit tW := poleRestrict_isUnit t hBasic.ge
  let v := htW.unit
  have hv : (v : Γ(X, W)) = tW := htW.unit_spec
  obtain ⟨P,hP,hDegree,_,hL⟩ := exists_monic_positivePole_kernel v l
  let d := P.natDegree
  let z : Γ(X, W) := aeval (↑v⁻¹ : Γ(X, W)) P
  obtain ⟨a₀,f,hDiff⟩ := hl z hL
  change Γ(X, U) at a₀
  change Γ(X, V) at f
  change s f - r a₀ = z at hDiff
  have hz : tW ^ d * z = r (aeval t P.reverse) := by
    have h := actualLaurentPole_clearDegree v P
    change (v : Γ(X, W)) ^ d * z = _ at h
    rw [hv] at h
    exact h.trans (aeval_algHom_apply r t P.reverse)
  have hX : Polynomial.X ∣ P.reverse - 1 := by
    apply Polynomial.X_dvd_iff.mpr
    rw [coeff_sub, coeff_zero_reverse, hP.leadingCoeff, coeff_one_zero, sub_self]
  obtain ⟨p₁,hp₁⟩ := hX
  have hp : P.reverse = 1 + Polynomial.X * p₁ := (sub_eq_iff_eq_add.mp hp₁).trans (add_comm _ _)
  let a := aeval t p₁ + t ^ (d - 1) * a₀
  have hPow : t ^ d = t * t ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hDegree]
  have hDen : aeval t P.reverse + t ^ d * a₀ = 1 + t * a := by
    rw [hp, map_add, map_one, map_mul, aeval_X, hPow]
    simp only [a, mul_add, mul_assoc, add_assoc]
  refine ⟨d,hDegree,a,f,?_⟩
  change tW ^ d * s f = r (1 + t * a)
  calc
    _ = tW ^ d * (z + r a₀) := congrArg (tW ^ d * ·) (sub_eq_iff_eq_add.mp hDiff)
    _ = r (aeval t P.reverse + t ^ d * a₀) := by rw [mul_add, hz, map_add, map_mul, map_pow]
    _ = _ := congrArg r hDen

set_option maxHeartbeats 875000 in
-- The inverse coordinate is formed on the same original basic open.
/-- The scalar pole equation gives actual reciprocal coordinates on the
original complement and on an original neighbourhood of the pole. -/
theorem exists_actualReciprocalPositivePoleCharts
    (U V : X.Opens) (hCover : U ⊔ V = ⊤) (t : Γ(X, U)) (hBasic : X.basicOpen t = U ⊓ V)
    (d : ℕ) (a : Γ(X, U)) (f : Γ(X, V))
    (hEq : (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) ^ d *
        actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) f =
          actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * a)) :
    let A := X.basicOpen (1 + t * a)
    ∃ g : Γ(X, A), A ⊔ V = ⊤ ∧
      (∃ w : Γ(X, A)ˣ,
        g = (actualPoleRestrict (X.basicOpen_le (1 + t * a)) t) ^ d * (w : Γ(X, A))) ∧
      actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
        actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1 := by
  let b := 1 + t * a
  let A := X.basicOpen b
  let hAU : A ≤ U := X.basicOpen_le b
  have hAv : A ⊔ V = ⊤ := by
    have hA : U ≤ A ⊔ X.basicOpen (-(t * a)) := by
      have hSub := X.basicOpen_add_le b (-(t * a))
      rw [show b + -(t * a) = 1 by simp [b], X.basicOpen_one] at hSub
      exact hSub
    have hNeg : X.basicOpen (-(t * a)) ≤ V := by
      rw [← neg_one_mul, X.basicOpen_mul, X.basicOpen_mul, hBasic]
      exact inf_le_right.trans (inf_le_left.trans inf_le_right)
    exact top_unique (hCover ▸ sup_le (hA.trans (sup_le_sup_left hNeg _)) le_sup_right)
  let w := (poleRestrict_isUnit b (le_refl A)).unit
  let g : Γ(X, A) := (actualPoleRestrict hAU t) ^ d * (↑w⁻¹ : Γ(X, A))
  refine ⟨g, hAv, ⟨w⁻¹, rfl⟩, ?_⟩
  let hZ : A ⊓ V ≤ U ⊓ V := inf_le_inf_right V hAU
  let α : Γ(X, A) ⟶ Γ(X, A ⊓ V) := actualPoleRestrict inf_le_left
  have hProd := congrArg (actualPoleRestrict hZ) hEq
  rw [map_mul, map_pow, actualPoleRestrict_comp, actualPoleRestrict_comp,
    actualPoleRestrict_comp] at hProd
  change α ((actualPoleRestrict hAU t) ^ d * (↑w⁻¹ : Γ(X, A))) *
    actualPoleRestrict inf_le_right f = 1
  rw [map_mul, map_pow, actualPoleRestrict_comp, mul_right_comm, hProd]
  change actualPoleRestrict (show A ⊓ V ≤ U from inf_le_left.trans hAU) b * α (↑w⁻¹) = 1
  rw [← actualPoleRestrict_comp (show A ⊓ V ≤ A from inf_le_left) hAU b]
  change α w.val * α (↑w⁻¹) = 1
  rw [← map_mul, show w.val * (↑w⁻¹ : Γ(X, A)) = 1 from w.mul_inv, map_one]

end WP.AlgebraicGeometry.MarkedCurves
