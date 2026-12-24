import Papers.WP.Proof.Geometry.Node.NodeBranchOriginPoints
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeFormalModel

/-! The original affine node coordinates and their images in the completed binary node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry

variable (K : Type*) [Field K]

/-- The actual node origin is cut out by the two polynomial coordinate classes. -/
theorem affineNodeOrigin_ideal_eq_span : (nodeOrigin K).asIdeal = Ideal.span {xClass K, yClass K} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hp : (p.coeff 0).coeff 0 = 0 := by
      change nodeResidue K (Ideal.Quotient.mk (nodeIdeal K) p) = 0 at ha
      simpa only [nodeResidue_mk] using ha
    obtain ⟨d, hd⟩ := Polynomial.X_dvd_iff.mpr hp
    have hdecomp : p = p.divX * outerY K + Polynomial.C d * innerX K := by
      calc
        p = p.divX * Polynomial.X + Polynomial.C (p.coeff 0) := (Polynomial.divX_mul_X_add p).symm
        _ = _ := by rw [hd, mul_comm (Polynomial.X : K[X]) d, map_mul]; rfl
    let I : Ideal (CoordinateRing K) := Ideal.span {xClass K, yClass K}
    have hx : xClass K ∈ I := Ideal.subset_span (by simp)
    have hy : yClass K ∈ I := Ideal.subset_span (by simp)
    rw [hdecomp, map_add, map_mul, map_mul]
    exact I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ hx)
  · refine Ideal.span_le.mpr ?_
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    change nodeResidue K a = 0
    rcases ha with rfl | rfl <;> simp

local notation "N" => SplitNodeFormalRing K
local notation "u" => Ideal.Quotient.mk _ (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K)
local notation "v" => Ideal.Quotient.mk _ (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)

private def affineNodePolynomialToFormal : K[X][Y] →ₐ[K] N :=
  { __ := Polynomial.eval₂RingHom (Polynomial.aeval (u : N)).toRingHom (v : N)
    commutes' c := by
      change Polynomial.eval₂ (Polynomial.aeval (u : N)).toRingHom (v : N) (Polynomial.C (Polynomial.C c)) = _
      rw [Polynomial.eval₂_C]
      exact (Polynomial.aeval (u : N)).commutes c }

private theorem affineNodePolynomialToFormal_innerX : affineNodePolynomialToFormal K (innerX K) = (u : N) := by
  change Polynomial.eval₂ (Polynomial.aeval (u : N)).toRingHom (v : N) (Polynomial.C Polynomial.X) = _
  rw [Polynomial.eval₂_C]
  exact Polynomial.aeval_X _

private theorem affineNodePolynomialToFormal_outerY : affineNodePolynomialToFormal K (outerY K) = (v : N) := by
  exact Polynomial.eval₂_X _ _

/-- The genuine polynomial node maps into the formal node by sending its two actual functions to the formal variables. -/
def affineNodeToFormal : CoordinateRing K →ₐ[K] N :=
  Ideal.Quotient.liftₐ (nodeIdeal K) (affineNodePolynomialToFormal K) (by
    intro p hp
    apply (show nodeIdeal K ≤ RingHom.ker (affineNodePolynomialToFormal K).toRingHom from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) hp
    change affineNodePolynomialToFormal K (innerX K * outerY K) = 0
    rw [map_mul, affineNodePolynomialToFormal_innerX, affineNodePolynomialToFormal_outerY, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

/-- The two affine coordinate classes are the original formal variable classes under the affine-to-formal map. -/
theorem affineNodeToFormal_coordinates :
    affineNodeToFormal K (xClass K) = (u : N) ∧ affineNodeToFormal K (yClass K) = (v : N) :=
  ⟨affineNodePolynomialToFormal_innerX K, affineNodePolynomialToFormal_outerY K⟩

/-- The formal constant coefficient on the original affine node is its actual origin residue. -/
theorem affineNodeToFormal_residue : (splitNodeFormalResidue K).comp (affineNodeToFormal K) = nodeResidue K := by
  ext a : 1
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (splitNodeFormalResidue K).toRingHom
    (p.eval₂ (Polynomial.aeval (u : N)).toRingHom (v : N)) = (p.coeff 0).coeff 0
  have hu : splitNodeFormalResidue K (u : N) = 0 := MvPowerSeries.constantCoeff_X _
  have hv : splitNodeFormalResidue K (v : N) = 0 := MvPowerSeries.constantCoeff_X _
  rw [Polynomial.hom_eval₂, show (splitNodeFormalResidue K).toRingHom (v : N) = 0 from hv, Polynomial.eval₂_at_zero]
  change (splitNodeFormalResidue K).toRingHom ((Polynomial.aeval (u : N)) (p.coeff 0)) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, show (splitNodeFormalResidue K).toRingHom (u : N) = 0 from hu,
    Polynomial.eval₂_at_zero]
  exact (splitNodeFormalResidue K).commutes _

end WP.AlgebraicGeometry
