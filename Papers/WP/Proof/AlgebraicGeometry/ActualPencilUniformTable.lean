import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniformProj
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineTableReduction

/-! Homogeneous multiplication and its affine readout agree over arbitrary rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace UniformFrame

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {o : ι} {K : Type} [CommRing K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A} [GradedAlgebra G]
    {s t : A} (B : UniformFrame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1)

local instance : Algebra K (Away G t) := (localScalar G t).toAlgebra

omit [Fintype ι] in
private theorem numerator_product (i j : ι) :
    homogeneousAwayNumerator G ht (d i + d j)
      ⟨B.v i * B.v j, SetLike.mul_mem_graded (B.mem _) (B.mem _)⟩ =
      Away.mk G ht (d i) (B.v i) (by simpa using B.mem i) *
      Away.mk G ht (d j) (B.v j) (by simpa using B.mem j) := by
  apply HomogeneousLocalization.val_injective
  change (Away.mk G ht (d i + d j) (B.v i * B.v j) _).val = _
  simp only [val_mul, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp [pow_add]

theorem onProj_table (c : Table d K)
    (he : ∀ i j, ∑ z : Monomial d (d i + d j), c ⟨(i, j), z⟩ •
      (B.basis (d i + d j) z).val = B.v i * B.v j) :
    (B.swap.onProj ht hs).table = c := by
  symm
  apply PencilLift.AffineFrame.unique
  intro i j
  have h : ∑ z : Monomial d (d i + d j), c ⟨(i, j), z⟩ • B.basis (d i + d j) z =
      (⟨B.v i * B.v j, SetLike.mul_mem_graded (B.mem _) (B.mem _)⟩ : G (d i + d j)) := by
    apply Subtype.ext
    change (G _).subtype _ = _
    rw [map_sum]
    simpa only [map_smul, Submodule.subtype_apply] using he i j
  have h' := congrArg (homogeneousAwayNumerator G ht _) h
  rw [map_sum, B.numerator_product ht] at h'
  have h'' := congrArg (Proj.awayToSection G t) h'
  rw [map_sum, map_mul] at h''
  refine Eq.trans ?_ h''
  refine Finset.sum_congr rfl fun z _ => ?_
  have hh (x : K) (v : G (d i + d j)) :
      homogeneousAwayNumerator G ht (d i + d j) (x • v) =
        localScalar G t x * homogeneousAwayNumerator G ht (d i + d j) v :=
    (homogeneousAwayNumerator G ht _).map_smul x v
  rw [hh, B.numerator_monomial hs ht, map_mul, map_mul, map_pow]
  have hc := ConcreteCategory.congr_hom (awayToSection_ground ht) (c ⟨(i, j), z⟩)
  exact congrArg (fun x => x * ((B.swap.onProj ht hs).y z.val.1 *
    (B.swap.coordinates ht hs).f ^ z.val.2)) hc.symm

end UniformFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
