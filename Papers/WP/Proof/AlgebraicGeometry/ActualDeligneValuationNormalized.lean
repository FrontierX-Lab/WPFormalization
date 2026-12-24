import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationIntegralTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedResiduePull
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLogTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedConormalTransport

/-! After residue normalization only the marked cotangent contributes. -/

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

theorem scale_pull :
    b.image (c.reframe t b hb) * Units.map (Spec.preimage t).hom.toMonoidHom c.scale =
      b.scale :=
  c.scale_transport b f t (actualStableMarkedSection_baseChange_isPullback G t k).w
    (overLine G t) hb (residue_pull G k t)

include hu in
theorem IntegralTriple.normalized [IsLocalRing V] [Algebra ℂ V] [Nontrivial K]
    {x : Triple F} {y : Triple E}
    (a : IntegralTriple F G t k h e c x) (z : b.Upgrade h y) :
    (a.triple.specialize t (Nat.lt_succ_of_lt hr)).transition z.triple (Iso.refl W) *
        (Units.map (Spec.preimage t).hom.toMonoidHom c.scale) ^ 2 * (b.scale ^ 2)⁻¹ =
      (x.specialize t hr).transition y e * b.image u := by
  rw [a.transition hr b hb u hu z, ← scale_pull b hb, mul_pow]
  apply mul_inv_eq_iff_eq_mul.mpr
  simp only [mul_assoc, mul_comm]

include hu in
theorem IntegralTriple.formula [IsLocalRing V] [Algebra ℂ V] [Nontrivial K]
    {x : Triple F} {y : Triple E}
    (a : IntegralTriple F G t k h e c x) (z : b.Upgrade h y) :
    ((a.triple.specialize t (Nat.lt_succ_of_lt hr)).transition z.triple (Iso.refl W) *
        (Units.map (Spec.preimage t).hom.toMonoidHom c.scale) ^ 2 * (b.scale ^ 2)⁻¹ : Kˣ).val =
      ((x.specialize t hr).transition y e : K) *
        b.psiRead (send t (conormalMap (sectionAt G k) (sectionAt W k) f t
          (actualStableMarkedSection_baseChange_isPullback G t k).w)
          (U := ⊤) (V := ⊤) le_rfl (c.psiRead.symm 1)) := by
  rw [a.normalized hr b hb u hu z,Units.val_mul]
  exact congrArg (((x.specialize t hr).transition y e : K) * ·)
    (c.conormal_factor b f t (actualStableMarkedSection_baseChange_isPullback G t k).w
      hb u hu).symm

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
