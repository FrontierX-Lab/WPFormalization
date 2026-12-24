import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedIsoDeterminant
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedNormalizer
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedResiduePull
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCotangentFrameIso

/-! The marked-frame identity for arbitrary isomorphisms on a contained chart. -/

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


open Coefficients
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
variable (e : F ≅ G) (x : Chart F j) (y : Chart G j)
    (l : y.U.val ≤ e.inv.iso.hom ⁻¹ᵁ x.U.val)
    (u : y.valuesˣ)
    (hu : e.inv.iso.hom.appLE _ _ l x.t = y.t * (u : y.values))

local notation "f" => Iso.hom (MarkedFamilyIso.iso (Iso.inv e))
local notation "b" => actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
  (F := F) (H := G) (Iso.inv e)
local notation "w" => Chart.ratio x y f b l
local notation "U" => kept F j h
local notation "W" => kept G j k
local notation "P" => Fresh.coverOf F
local notation "Q" => Fresh.coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)

open WP.Geometry.IntrinsicConormalMatching.Coherence

local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of R)

variable (r : unit (pt R) ≅ markedCotangent F j)
    (s : unit (pt R) ≅ markedCotangent G j)

theorem scale_iso :
    y.image w * x.scale = y.scale := by
  have he := x.scale_transport y f (𝟙 _) ((e.inv.marks j).trans (Category.id_comp _).symm)
    b l (residue_iso F j e)
  rw [Spec.preimage_id] at he
  exact he

include hu in
theorem psi_iso :
    x.psiUnit r * y.image u =
      Units.map (γ).hom.hom.toMonoidHom
        (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom j ≪≫ s.symm)) *
        y.psiUnit s := by
  have hp := x.psi_transport y f (𝟙 _) ((e.inv.marks j).trans (Category.id_comp _).symm)
    l u hu (overId e j) (overId_hom e j) r s
  rw [overId_coefficient, Spec.preimage_id] at hp
  exact hp

private theorem normalize_change {H : Type} [CommGroup H]
    (m n p q a c r s v : H)
    (hm : m = n * (q ^ 2 * p)) (hc : q * a = c) (hv : r * p = v * s) :
    m * (a ^ 2 * r) * (c ^ 2 * s)⁻¹ = n * v := by
  rw [mul_inv_eq_iff_eq_mul,hm,← hc,mul_pow]
  calc
    _ = n * (q ^ 2 * a ^ 2 * (r * p)) := by ac_rfl
    _ = _ := by rw [hv]; ac_rfl

include hu in
theorem iso_frames [Nontrivial R] {a : Triple U} {c : Triple W}
    (z : x.Upgrade h a) (v : y.Upgrade k c) :
    z.triple.transition v.triple e * x.normalizer r * (y.normalizer s)⁻¹ =
      a.transition c (oldIso j h k e) * Units.map (γ).hom.hom.toMonoidHom
        (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom j ≪≫ s.symm)) :=
  normalize_change _ _ _ _ _ _ _ _ _ (iso_transition j h k e x y l u hu z v)
    (scale_iso j e x y l) (psi_iso j e x y l u hu r s)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
