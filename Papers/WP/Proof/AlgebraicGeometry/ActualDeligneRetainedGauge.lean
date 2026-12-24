import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedFrameComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTripleSpanFormula

/-! Canonical comparison in arbitrary bases, and its evaluation through another model. -/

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

variable {H : StableMarkedCurveFamily (pt R) g n}
    (e : F ≅ G)
    (r : unit (pt R) ≅ markedCotangent F j) (s : unit (pt R) ≅ markedCotangent G j)
    (m : H ≅ kept F j h) (x : Triple F) (a : Triple H)
    {c : Chart F j} {b : Chart G j}
    {v : Triple (kept F j h)} {y : Triple (kept G j k)}
    (z : c.Upgrade h v)

def gauge : Rˣ :=
  (x.transition z.triple (Iso.refl F))⁻¹ * a.transition v m * c.normalizer r

theorem gauge_spec :
    x.transition z.triple (Iso.refl F) * gauge j h r m x a z * (c.normalizer r)⁻¹ =
      a.transition v m := by
  rw [gauge,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,mul_inv_cancel,mul_one]

private theorem compose_value {H : Type} [CommGroup H] {a b c d x y u z v : H}
    (h₁ : a * x * y⁻¹ = b) (h₂ : c * y * u⁻¹ = d * v) (hz : z = c * a) :
    z * x * u⁻¹ = d * b * v := by
  rw [hz,mul_assoc c a,mul_inv_eq_iff_eq_mul.mp h₁]
  calc
    _ = (c * y * u⁻¹) * b := by ac_rfl
    _ = _ := by rw [h₂]; ac_rfl

variable [IsLocalRing R] [Algebra ℂ R] (hr : 2 < 2 * g + n)

include hr in
theorem gauge_through (w : b.Upgrade k y) :
    x.transition w.triple e * gauge j h r m x a z * (b.normalizer s)⁻¹ =
      a.transition y (m ≪≫ oldIso j h k e) * markValue j e r s := by
  rw [Triple.transition_comp a v]
  have hs := x.transition_comp z.triple w.triple (Iso.refl F) e
  rw [Iso.refl_trans] at hs
  exact compose_value (gauge_spec j h r m x a z)
    (compare_frames j h k hr e r s z w) hs

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
