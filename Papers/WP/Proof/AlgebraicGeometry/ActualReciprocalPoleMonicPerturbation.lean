import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualReciprocalProjectiveLineMap

/-! Adding a regular affine correction to sufficiently high polynomial powers
of an original reciprocal coordinate preserves its actual pole set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private def groundRestriction {U V : X.Opens} (h : V ≤ U) :
    letI := actualOpenGroundAlgebra q U
    letI := actualOpenGroundAlgebra q V
    Γ(X, U) →ₐ[K] Γ(X, V) :=
  letI : Algebra K Γ(X, U) := actualOpenGroundAlgebra q U
  letI : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  { toRingHom := (actualPoleRestrict h).hom
    commutes' := fun r =>
      actualPoleRestrict_comp h le_top (WP.Geometry.GroundSections.constants q r) }

set_option maxHeartbeats 2000000 in
-- The original principal localization supplies an actual finite pole order for the correction.
/-- A regular section on the original finite chart, plus high powers
of its original coordinate times a monic polynomial, has exactly the
same pole locus as that coordinate. -/
theorem exists_actualReciprocalMonicPolePerturbation
    (U V : X.Opens) (hU : IsAffineOpen U) (hCover : U ⊔ V = ⊤) (t : Γ(X, U))
    (hBasic : X.basicOpen t = U ⊓ V) (f b : Γ(X, V))
    (hInv : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t *
      actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) f = 1)
    (P : K[X]) (hP : P.Monic) :
    letI := actualOpenGroundAlgebra q V
    ∃ bound : ℕ, ∀ d ≥ bound, ∃ (A : X.Opens) (g : Γ(X, A)),
      A ⊔ V = ⊤ ∧ X.basicOpen g = A ⊓ V ∧
        actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
          actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right)
            (b + aeval f (Polynomial.X ^ d * P)) = 1 := by
  let W := U ⊓ V
  let : Algebra K Γ(X, U) := actualOpenGroundAlgebra q U
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  let : Algebra K Γ(X, W) := actualOpenGroundAlgebra q W
  let r : Γ(X, U) →ₐ[K] Γ(X, W) := groundRestriction q inf_le_left
  let s : Γ(X, V) →ₐ[K] Γ(X, W) := groundRestriction q inf_le_right
  let : Algebra Γ(X, U) Γ(X, W) := r.toRingHom.toAlgebra
  let : IsLocalization.Away t Γ(X, W) :=
    hU.isLocalization_of_eq_basicOpen t (homOfLE inf_le_left) hBasic.symm
  have hInv' : r t * s f = 1 := hInv
  have hv : IsUnit (r t) := ⟨⟨r t, s f, hInv', (mul_comm _ _).trans hInv'⟩, rfl⟩
  let v := hv.unit
  have hv₁ : (v : Γ(X, W)) = r t := hv.unit_spec
  have hv₂ : (↑v⁻¹ : Γ(X, W)) = s f := by
    calc
      _ = (↑v⁻¹ : Γ(X, W)) * (v * s f) := by rw [hv₁, hInv', mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨⟨x,c⟩,hc⟩ := IsLocalization.surj (Submonoid.powers t) (s b)
  obtain ⟨m,hm⟩ := c.property
  change s b * r c.val = r x at hc
  rw [← hm, map_pow, mul_comm] at hc
  refine ⟨m + 1, fun d hd => ?_⟩
  let p : K[X] := Polynomial.X ^ d * P
  have hp : p.Monic := (monic_X_pow d).mul hP
  let n := p.natDegree
  have hn : n = d + P.natDegree := by
    dsimp only [n, p]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hP.ne_zero, natDegree_X_pow]
  have hm₀ : m + 1 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  let β : Γ(X, V) := b + aeval f p
  have hRev : (r t) ^ n * aeval (s f) p = r (aeval t p.reverse) := by
    have h := actualLaurentPole_clearDegree v p
    rw [hv₁, hv₂] at h
    exact h.trans (aeval_algHom_apply r t p.reverse)
  have hX : Polynomial.X ∣ p.reverse - 1 := by
    apply Polynomial.X_dvd_iff.mpr
    rw [coeff_sub, coeff_zero_reverse, hp.leadingCoeff, coeff_one_zero, sub_self]
  obtain ⟨p₁,hp₁⟩ := hX
  have hR : p.reverse = 1 + Polynomial.X * p₁ :=
    (sub_eq_iff_eq_add.mp hp₁).trans (add_comm _ _)
  let c : Γ(X, U) := aeval t p₁ + t ^ (n - m - 1) * x
  have hDen : aeval t p.reverse + t ^ (n - m) * x = 1 + t * c := by
    rw [hR, map_add, map_one, map_mul, aeval_X]
    have he : n - m = (n - m - 1) + 1 := by omega
    calc
      1 + t * aeval t p₁ + t ^ (n - m) * x =
          1 + t * aeval t p₁ + (t * t ^ (n - m - 1)) * x :=
        congrArg (fun a => 1 + t * aeval t p₁ + a * x)
          ((congrArg (fun i : ℕ => t ^ i) he).trans (pow_succ' _ _))
      _ = 1 + t * c := by simp only [c, mul_add, mul_assoc, add_assoc]
  have hβ : (r t) ^ n * s β = r (1 + t * c) := by
    change (r t) ^ n * s (b + aeval f p) = _
    rw [map_add, ← aeval_algHom_apply s f p, mul_add, hRev]
    have hB : (r t)^n * s b = r (t^(n-m) * x) := by
      calc
        _ = (r t)^(n-m) * ((r t)^m * s b) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [hc, map_mul, map_pow]
    rw [hB, add_comm, ← map_add, hDen]
  let A := X.basicOpen (1 + t * c)
  have hAU : A ≤ U := X.basicOpen_le _
  obtain ⟨g, hAv, ⟨w, hg⟩, hfg⟩ :=
    exists_actualReciprocalPositivePoleCharts U V hCover t hBasic n c β hβ
  refine ⟨A, g, hAv, ?_, hfg⟩
  rw [hg, X.basicOpen_mul, X.basicOpen_pow _ hn₀, X.basicOpen_of_isUnit w.isUnit,
    Scheme.basicOpen_res, hBasic, ← inf_assoc, inf_eq_left.mpr hAU, inf_eq_left.mpr inf_le_left]

end WP.AlgebraicGeometry.MarkedCurves
