import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationNormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedNormalizer

/-! The normalized determinant transition after changing the chosen cotangent frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained



open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

open Sections WP.Geometry.SectionConormal.Comparison

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V]
    {K : Type} [CommRing K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

variable (t : pt K ⟶ pt V)
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)


variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G t) k))
    (e : cartesianStableFamily F t ≅
      kept (cartesianStableFamily G t) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n)
variable {F G t k h e} {c : Chart G k}
    (b : Chart (cartesianStableFamily G t) k)
    (hb : b.U.val ≤ pullback.fst G.prestable.projection t ⁻¹ᵁ c.U.val)
    (u : b.valuesˣ)
    (hu : (pullback.fst G.prestable.projection t).appLE _ _ hb c.t = b.t * (u : b.values))

local notation "f" => pullback.fst q t

variable (r : unit (pt V) ≅ markedCotangent G k)

include hu in
theorem psi_pull :
    Units.map (Spec.preimage t).hom.toMonoidHom (c.psiUnit r) * b.image u =
      b.psiUnit (pulledFrame G t k r) := by
  let _ := stableMarkedCotangent_baseChangeMap_isIso G t k
  have hs := c.psi_transport b f t (actualStableMarkedSection_baseChange_isPullback G t k).w
    hb u hu (asIso (stableMarkedCotangent_baseChangeMap G t k)) rfl r (pulledFrame G t k r)
  rw [pulledFrame_identity,map_one,one_mul] at hs
  exact hs

private theorem normalize_factor {H : Type} [CommGroup H]
    (m n s z w j l : H) (hm : m * s * z⁻¹ = n * w) (hl : j * w = l) :
    m * (s * j) * (z * l)⁻¹ = n := by
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul.mp hm,← hl]
  ac_rfl

include hu in
theorem IntegralTriple.in_frames [IsLocalRing V] [Algebra ℂ V] [Nontrivial K]
    {x : Triple F} {y : Triple E}
    (a : IntegralTriple F G t k h e c x) (z : b.Upgrade h y) :
    (a.triple.specialize t (Nat.lt_succ_of_lt hr)).transition z.triple (Iso.refl W) *
        Units.map (Spec.preimage t).hom.toMonoidHom (c.normalizer r) *
          (b.normalizer (pulledFrame G t k r))⁻¹ = (x.specialize t hr).transition y e := by
  rw [Chart.normalizer,Chart.normalizer,map_mul,map_pow]
  exact normalize_factor _ _ _ _ _ _ _ (a.normalized hr b hb u hu z) (psi_pull b hb u hu r)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
