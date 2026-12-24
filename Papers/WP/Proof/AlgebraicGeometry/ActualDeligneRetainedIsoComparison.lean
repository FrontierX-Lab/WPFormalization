import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedIsoParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedIsoNormalized

/-! A determinant comparison on any pair of marked charts. -/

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

theorem oldIso_refl :
    oldIso j h h (Iso.refl F) = Iso.refl U := by
  exact congrArg Iso.symm (show (oldIso j h h (Iso.refl F)).symm = Iso.refl U by
    apply Iso.ext
    rfl)

def markValue (e : F ≅ G)
    (r : unit (pt R) ≅ markedCotangent F j) (s : unit (pt R) ≅ markedCotangent G j) :=
  Units.map (γ).hom.hom.toMonoidHom
    (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom j ≪≫ s.symm))

variable [Nontrivial R] (e : F ≅ G)
    (r : unit (pt R) ≅ markedCotangent F j) (s : unit (pt R) ≅ markedCotangent G j)
    {x : Chart F j} {y : Chart G j}
    {a : Triple (kept F j h)} {c : Triple (kept G j k)}

theorem nested_frames (z : x.Upgrade h a) (v : y.Upgrade k c)
    (l : y.U.val ≤ e.inv.iso.hom ⁻¹ᵁ x.U.val) :
    z.triple.transition v.triple e * x.normalizer r * (y.normalizer s)⁻¹ =
      a.transition c (oldIso j h k e) * markValue j e r s := by
  obtain ⟨u,hu⟩ := iso_parameter j h k e x y l
  exact iso_frames j h k e x y l u hu r s z v

theorem nested_refl {m : Chart G j} {d : Triple W}
    (v : y.Upgrade k c) (w : m.Upgrade k d) (l : m.U.val ≤ y.U.val) :
    v.triple.transition w.triple (Iso.refl G) * y.normalizer s * (m.normalizer s)⁻¹ =
      c.transition d (Iso.refl W) := by
  have hs := nested_frames j k k (Iso.refl G) s s v v (le_refl y.U.val)
  rw [oldIso_refl,Triple.transition_id,Triple.transition_id,one_mul,one_mul,mul_inv_cancel] at hs
  have ht := nested_frames j k k (Iso.refl G) s s v w l
  rw [oldIso_refl,← hs,mul_one] at ht
  exact ht

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
