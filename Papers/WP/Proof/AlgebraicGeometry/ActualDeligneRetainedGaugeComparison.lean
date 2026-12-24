import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGauge

/-! The gauge compares arbitrary old and new logarithmic frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    (j : Fin (n + 1))
    {F G : StableMarkedCurveFamily (pt R) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (k : HasFiniteGeometricAutomorphisms (Relative.retained G j))


open WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of R)
local notation "U" => kept F j h
local notation "W" => kept G j k

private theorem two_values {A : Type} [CommGroup A] {a b c d x y u z : A}
    (h₁ : a * b * x * u⁻¹ = c * d * z) (h₂ : a * y * u⁻¹ = c) :
    b * x * y⁻¹ = d * z := by
  rw [mul_inv_eq_iff_eq_mul]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := u⁻¹)
  calc
    _ = a * b * x * u⁻¹ := by ac_rfl
    _ = c * d * z := h₁
    _ = _ := by rw [← h₂]; ac_rfl

variable [IsLocalRing R] [Algebra ℂ R] (hr : 2 < 2 * g + n)
    {H J : StableMarkedCurveFamily (pt R) g n}
    (e : F ≅ G) (q : H ≅ J)
    (r : unit (pt R) ≅ markedCotangent F j) (s : unit (pt R) ≅ markedCotangent G j)
    (m : H ≅ kept F j h) (u : J ≅ kept G j k) (x : Triple F) (y : Triple G)
    (a : Triple H) (d : Triple J)
    {c : Chart F j} {b : Chart G j}
    {v : Triple (kept F j h)} {t : Triple (kept G j k)}
    (z : c.Upgrade h v) (w : b.Upgrade k t)

include hr in
theorem gauge_comparison (he : m ≪≫ oldIso j h k e = q ≪≫ u) :
    x.transition y e * gauge j h r m x a z * (gauge j k s u y d w)⁻¹ =
      a.transition d q * markValue j e r s := by
  have h₁ := gauge_through j h k e r s m x a z hr w
  have h₂ := gauge_spec j k s u y d w
  have h₃ := x.transition_comp y w.triple e (Iso.refl G)
  rw [Iso.trans_refl] at h₃
  rw [h₃,he,Triple.transition_comp a d] at h₁
  exact two_values h₁ h₂

include hr in
theorem gauge_independent {b' : Chart F j} {t' : Triple U} (w' : b'.Upgrade h t') :
    gauge j h r m x a z = gauge j h r m x a w' := by
  have hs := nested_frames j h h (Iso.refl F) r r z z (le_refl c.U.val)
  rw [oldIso_refl,Triple.transition_id,Triple.transition_id,one_mul,one_mul,mul_inv_cancel] at hs
  have ht := gauge_comparison j h h hr (Iso.refl F) (Iso.refl H) r r m m x x a a z w'
    (by rw [oldIso_refl,Iso.refl_trans,Iso.trans_refl])
  rw [Triple.transition_id,Triple.transition_id,← hs,one_mul,one_mul] at ht
  exact mul_inv_eq_one.mp ht

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
