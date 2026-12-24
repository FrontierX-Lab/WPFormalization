import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart
import Mathlib.Tactic.LinearCombination

/-! The original marked neighbourhood carries the two coordinates of the marked short chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev relativeOpenGroundAlgebra (O : X.Opens) : Algebra K Γ(X, O) :=
  ((constants q ≫ actualPoleRestrict (show O ≤ (⊤ : X.Opens) from le_top)).hom).toAlgebra

set_option maxHeartbeats 1350000 in
-- The denominator is inverted only on the genuine original principal overlap.
/-- The short coordinates extend projectively over the actual pole. The
first marked coordinate has the original simple vanishing parameter. -/
theorem exists_actualRelativeShortCubicInfinityChart
    (U V : X.Opens) (hU : IsAffineOpen U)
    (t : Γ(X, U)) (hReg : t ∈ nonZeroDivisorsRight Γ(X, U))
    (hBasic : X.basicOpen t = U ⊓ V)
    (x y : Γ(X, V)) (a b : Γ(X, U)) (A B : K)
    (hPX : X.basicOpen (1 + t * a) ⊔ V = ⊤)
    (hPY : X.basicOpen (1 + t * b) ⊔ V = ⊤)
    (hx : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t ^ 2 *
      actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) x =
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * a))
    (hy : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t ^ 3 *
      actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) y =
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * b))
    (hEq : letI := relativeOpenGroundAlgebra q V
      y ^ 2 = x ^ 3 + algebraMap K Γ(X, V) A * x + algebraMap K Γ(X, V) B) :
    ∃ (P : X.Opens) (hPU : P ≤ U) (u v : Γ(X, P)),
      IsAffineOpen P ∧ P ⊔ V = ⊤ ∧
      (∃ e f : Γ(X, P)ˣ, u = actualPoleRestrict hPU t * e ∧
        v = (actualPoleRestrict hPU t) ^ 3 * f) ∧
      (letI := relativeOpenGroundAlgebra q P
       v = u ^ 3 + algebraMap K Γ(X, P) A * u * v ^ 2 + algebraMap K Γ(X, P) B * v ^ 3) ∧
      (actualPoleRestrict (show P ⊓ V ≤ P from inf_le_left) u *
        actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right) y =
          actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right) x) ∧
      actualPoleRestrict (show P ⊓ V ≤ P from inf_le_left) v *
        actualPoleRestrict (show P ⊓ V ≤ V from inf_le_right) y = 1 := by
  let δx := 1 + t * a
  let δy := 1 + t * b
  let P := X.basicOpen (δx * δy)
  let hPU : P ≤ U := X.basicOpen_le (δx * δy)
  have hPcover : P ⊔ V = ⊤ := by
    change X.basicOpen (δx * δy) ⊔ V = ⊤
    rw [X.basicOpen_mul, sup_inf_right, hPX, hPY, inf_top_eq]
  have hUnit (d : Γ(X, U)) (hd : P ≤ X.basicOpen d) : IsUnit (actualPoleRestrict hPU d) := by
    rw [← actualPoleRestrict_comp hd (X.basicOpen_le d)]
    exact (X.toRingedSpace.isUnit_res_basicOpen d).map (actualPoleRestrict hd).hom
  have hUnitX : IsUnit (actualPoleRestrict hPU δx) := hUnit δx (by
    change X.basicOpen (δx * δy) ≤ X.basicOpen δx
    rw [X.basicOpen_mul]
    exact inf_le_left)
  have hUnitY : IsUnit (actualPoleRestrict hPU δy) := hUnit δy (by
    change X.basicOpen (δx * δy) ≤ X.basicOpen δy
    rw [X.basicOpen_mul]
    exact inf_le_right)
  let e := hUnitX.unit
  let f := hUnitY.unit
  let τ := actualPoleRestrict hPU t
  let u := τ * (↑(e * f⁻¹) : Γ(X, P))
  let v := τ ^ 3 * (↑f⁻¹ : Γ(X, P))
  let W := P ⊓ V
  let r := actualPoleRestrict (show W ≤ P from inf_le_left)
  let s := actualPoleRestrict (show W ≤ V from inf_le_right)
  let WU : W ≤ U ⊓ V := inf_le_inf_right V hPU
  have hXW : r τ ^ 2 * s x = r (actualPoleRestrict hPU δx) := by
    change (actualPoleRestrict inf_le_left t) ^ 2 * actualPoleRestrict inf_le_right x =
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) δx at hx
    have h := congrArg (actualPoleRestrict WU) hx
    simp only [r, τ, map_mul, map_pow, actualPoleRestrict_comp] at h ⊢
    exact h
  have hYW : r τ ^ 3 * s y = r (actualPoleRestrict hPU δy) := by
    change (actualPoleRestrict inf_le_left t) ^ 3 * actualPoleRestrict inf_le_right y =
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) δy at hy
    have h := congrArg (actualPoleRestrict WU) hy
    simp only [r, τ, map_mul, map_pow, actualPoleRestrict_comp] at h ⊢
    exact h
  have hE : r (↑e : Γ(X, P)) = r (actualPoleRestrict hPU δx) := congrArg r hUnitX.unit_spec
  have hF : r (↑f : Γ(X, P)) = r (actualPoleRestrict hPU δy) := congrArg r hUnitY.unit_spec
  have hUnitInv : r (↑f : Γ(X, P)) * r (↑f⁻¹ : Γ(X, P)) = 1 := by
    calc
      _ = r ((↑f : Γ(X, P)) * (↑f⁻¹ : Γ(X, P))) := (map_mul r.hom _ _).symm
      _ = r 1 := congrArg (fun z : Γ(X, P) => r z) f.mul_inv
      _ = 1 := map_one r.hom
  have hRecV : r v * s y = 1 := by
    calc
      _ = (r τ ^ 3 * s y) * r (↑f⁻¹ : Γ(X, P)) := by simp only [v, map_mul, map_pow]; ac_rfl
      _ = _ := by rw [hYW, ← hF, hUnitInv]
  have hRecU : r u * s y = s x := by
    calc
      _ = (r τ ^ 3 * s y) * r (↑f⁻¹ : Γ(X, P)) * s x := by
        simp only [u, Units.val_mul, map_mul]
        rw [hE, ← hXW]
        ring
      _ = _ := by rw [hYW, ← hF, hUnitInv, one_mul]
  let := relativeOpenGroundAlgebra q P
  let := relativeOpenGroundAlgebra q V
  have hAffineP : IsAffineOpen P := hU.basicOpen _
  have hBasicW : X.basicOpen τ = W := by
    change X.basicOpen (X.presheaf.map (homOfLE hPU).op t) = _
    rw [X.basicOpen_res, hBasic, ← inf_assoc, inf_eq_left.mpr hPU]
  have hRegP : τ ∈ nonZeroDivisors Γ(X, P) := by
    rw [nonZeroDivisorsRight_eq_nonZeroDivisors] at hReg
    let : Algebra Γ(X, U) Γ(X, P) := (actualPoleRestrict hPU).hom.toAlgebra
    let : IsLocalization.Away (δx * δy) Γ(X, P) := hU.isLocalization_basicOpen _
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (δx * δy)) Γ(X, P) hReg
  have hInjective : Function.Injective r := by
    let : Algebra Γ(X, P) Γ(X, W) := r.hom.toAlgebra
    let : IsLocalization.Away τ Γ(X, W) :=
      hAffineP.isLocalization_of_eq_basicOpen τ (homOfLE inf_le_left) hBasicW.symm
    apply IsLocalization.injective (M := Submonoid.powers τ) Γ(X, W)
    rintro _ ⟨n, rfl⟩
    exact pow_mem hRegP n
  have hScalar (c : K) : r (algebraMap K Γ(X, P) c) = s (algebraMap K Γ(X, V) c) := by
    change actualPoleRestrict inf_le_left (actualPoleRestrict le_top (constants q c)) =
      actualPoleRestrict (show W ≤ V from inf_le_right)
        (actualPoleRestrict le_top (constants q c))
    rw [actualPoleRestrict_comp, actualPoleRestrict_comp]
  refine ⟨P, hPU, u, v, hAffineP, hPcover, ⟨e * f⁻¹, f⁻¹, rfl, rfl⟩, ?_, hRecU, hRecV⟩
  apply hInjective
  have hYv : r v ^ 3 * s y ^ 2 = r v := by
    calc
      _ = r v * (r v * s y) ^ 2 := by ring
      _ = _ := by rw [hRecV, one_pow, mul_one]
  have hReadU : r u = r v * s x := by
    calc
      _ = (r v * s y) * r u := by rw [hRecV, one_mul]
      _ = r v * (r u * s y) := by ac_rfl
      _ = _ := by rw [hRecU]
  have hEquation := congrArg s hEq
  simp only [map_pow, map_add, map_mul] at hEquation ⊢
  calc
    _ = r v ^ 3 * s y ^ 2 := hYv.symm
    _ = _ := by rw [hScalar, hScalar, hReadU]; linear_combination (r v ^ 3) * hEquation

end WP.AlgebraicGeometry.MarkedCurves
