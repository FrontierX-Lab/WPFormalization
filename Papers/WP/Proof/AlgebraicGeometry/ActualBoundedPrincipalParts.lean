import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedPoleSurjection

/-! Simultaneous prescribed principal parts on the actual two-open cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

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


variable [NoetherianSpace X] [Module.Finite K (nativeStructureCohomology q 1)]
    (U V : X.Opens) (hCover : U ⊔ V = ⊤) (t : Γ(X, U)) (hBasic : X.basicOpen t = U ⊓ V)

include hCover hBasic in
theorem prescribed (d : ℕ) (hd : 2 * Module.finrank K (nativeStructureCohomology q 1) + 2 ≤ d)
    (a : Γ(X, U)) : ∃ (b : Γ(X, U)) (f : Γ(X, V)),
      (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) ^ d *
        actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) f =
          actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (a + t * b) := by
  let O : Bool → X.Opens := fun b => if b then V else U
  have hCov : iSup O = ⊤ := by rw [iSup_bool_eq]; simpa [O, sup_comm] using hCover
  let W := U ⊓ V
  let : Algebra K Γ(X, W) := actualOpenGroundAlgebra q W
  let : Algebra K Γ(X, U) := actualOpenGroundAlgebra q U
  obtain ⟨l,hl⟩ := exists_actualTwoOpenNativeObstruction q O hCov
  let r : Γ(X, U) →ₐ[K] Γ(X, W) := openGroundRestrict q inf_le_left
  let s : Γ(X, V) →+* Γ(X, W) := (actualPoleRestrict inf_le_right).hom
  have ht : IsUnit (r t) := by
    change IsUnit (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t)
    rw [← actualPoleRestrict_comp hBasic.ge (X.basicOpen_le t)]
    exact (X.toRingedSpace.isUnit_res_basicOpen t).map (actualPoleRestrict hBasic.ge).hom
  exact full_high r s t ht.unit ht.unit_spec l hl d hd a

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
