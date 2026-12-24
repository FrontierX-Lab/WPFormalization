import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedIsoComparison

/-! The normalized comparison is independent of all affine and jet basis choices. -/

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

variable [IsLocalRing R] [Algebra ℂ R] (hr : 2 < 2 * g + n)
    (e : F ≅ G)
    (r : unit (pt R) ≅ markedCotangent F j) (s : unit (pt R) ≅ markedCotangent G j)
    {x : Chart F j} {y : Chart G j}
    {a : Triple (kept F j h)} {c : Triple (kept G j k)}

include hr in
theorem compare_frames (z : x.Upgrade h a) (v : y.Upgrade k c) :
    z.triple.transition v.triple e * x.normalizer r * (y.normalizer s)⁻¹ =
      a.transition c (oldIso j h k e) * markValue j e r s := by
  obtain ⟨m,hm,hv⟩ := common_chart j e x y
  obtain ⟨w⟩ := m.upgrade_exists k c hr
  have hs := nested_frames j h k e r s z w hm
  have ht := nested_refl j k s v w hv
  rw [Triple.transition_id,mul_inv_eq_iff_eq_mul,one_mul] at ht
  have he := z.triple.transition_comp v.triple w.triple e (Iso.refl G)
  rw [Iso.trans_refl] at he
  rw [← hs,he,← ht,mul_inv_rev]
  simp only [mul_assoc,mul_comm,mul_left_comm,mul_inv_cancel,one_mul]

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
