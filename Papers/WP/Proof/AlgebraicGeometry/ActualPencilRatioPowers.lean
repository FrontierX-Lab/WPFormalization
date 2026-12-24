import Papers.WP.Proof.AlgebraicGeometry.ActualPencilRatioOpen

/-! Restriction and the power rule for sections of the actual Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


variable [GradedAlgebra G]

open PencilLift
variable (hs : s ∈ G 1) (ht : t ∈ G 1)

theorem ratio_cross (n : ℕ) (v : A) (hv : v ∈ G n) :
    awayMap G hs (rfl : t * s = t * s) (Away.mk G ht n v (by simpa using hv)) =
      awayMap G hs (rfl : t * s = t * s) (Away.mk G ht 1 s (by simpa using hs)) ^ n *
      awayMap G ht (mul_comm t s) (Away.mk G hs n v (by simpa using hv)) := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul, val_pow, awayMap_mk, Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    pow_one, mul_pow]
  ring

theorem ratio_inv :
    awayMap G hs (rfl : t * s = t * s) (Away.mk G ht 1 s (by simpa using hs)) *
      awayMap G ht (mul_comm t s) (Away.mk G hs 1 t (by simpa using ht)) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul, val_one, awayMap_mk, Away.val_mk, Localization.mk_mul, pow_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ac_rfl

variable {w : A} {W : (Proj G).Opens}

theorem section_res (h : w = t * s) (e : W = Proj.basicOpen G w)
    (l : W ≤ Proj.basicOpen G t) (z : Away G t) :
    (Proj G).presheaf.map (homOfLE l).op (Proj.awayToSection G t z) =
      (Proj G).presheaf.map (eqToHom e).op (Proj.awayToSection G w (awayMap G hs h z)) := by
  subst W
  have ha := congrArg (fun f : CommRingCat.of (Away G t) ⟶ Γ(Proj G, Proj.basicOpen G w) => f z)
    (Proj.awayMap_awayToSection G hs h)
  simp only [eqToHom_refl, op_id]
  exact ha.symm

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
