import Papers.WP.Proof.AlgebraicGeometry.ActualSocleAffineCharts

/-! Affine coordinates on a family from coordinates modulo the socle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover

variable {X X₀ T S Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]
local notation "ι" => algebraMap A B

abbrev closed (e : A) := A ⧸ Ideal.span {e}

abbrev reduce (e : A) : A →+* closed e := Ideal.Quotient.mk _

theorem reduce_eq_zero {e x : A} : reduce e x = 0 ↔ e ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem reduce_eq {e x y : A} : reduce e x = reduce e y ↔ e ∣ x - y := by
  rw [← reduce_eq_zero, map_sub, sub_eq_zero]

theorem reduce_surjective (e : A) : Function.Surjective (reduce e) :=
  Ideal.Quotient.mk_surjective

theorem reduce_ext {C : CommRingCat.{0}} {e : A}
    {u v : CommRingCat.of (closed e) ⟶ C}
    (h : CommRingCat.ofHom (reduce e) ≫ u = CommRingCat.ofHom (reduce e) ≫ v) : u = v := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := reduce_surjective e z
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x

variable (B) in
def cutBase (e : A) : closed e →+* closed (ι e) :=
  Ideal.Quotient.lift _ ((reduce (ι e)).comp ι) (by
    intro x hx
    exact reduce_eq_zero.mpr (map_dvd _ (Ideal.mem_span_singleton.mp hx)))

theorem cutBase_reduce (e a : A) :
    cutBase B e (reduce e a) = reduce (ι e) (ι a) := rfl

variable (B) in
theorem cut_pushout (e : A) :
    IsPushout (CommRingCat.ofHom ι) (CommRingCat.ofHom (reduce e))
      (CommRingCat.ofHom (reduce (ι e))) (CommRingCat.ofHom (cutBase B e)) := by
  have hw : CommRingCat.ofHom ι ≫ CommRingCat.ofHom (reduce (ι e)) =
      CommRingCat.ofHom (reduce e) ≫ CommRingCat.ofHom (cutBase B e) :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  apply IsPushout.mk' hw
  · intro _ _ _ h _
    exact reduce_ext h
  intro T a b h
  have he : a.hom (ι e) = 0 := by
    change (CommRingCat.ofHom ι ≫ a) e = 0
    rw [h, CommRingCat.comp_apply]
    change b (reduce e e) = 0
    rw [reduce_eq_zero.mpr (dvd_refl _), map_zero]
  have hz : ∀ x ∈ Ideal.span {ι e}, a.hom x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, he, zero_mul]
  let l := CommRingCat.ofHom (Ideal.Quotient.lift _ a.hom hz)
  have hl : CommRingCat.ofHom (reduce (ι e)) ≫ l = a :=
    CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk _ _ hz)
  refine ⟨l, hl, reduce_ext ?_⟩
  rw [← Category.assoc, ← hw, Category.assoc, hl, h]

variable (B) in
abbrev cutProjection (e : A) := Spec.map (CommRingCat.ofHom (cutBase B e))

variable (B) in
theorem cut_square (e : A) :
    IsPullback (cut (ι e)) (cutProjection B e) (Spec.algebraMap A B) (cut e) :=
  (cut_pushout B e).op.flip.map Scheme.Spec

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
