import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedRingIso
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLogTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoAdapted

/-! Normalize the change of adapted bases under isomorphisms on nested charts. -/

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

include hu in
theorem iso_columns (d : ℕ) :
    letI := x.algebra
    letI := y.algebra
    Transfers x.t y.t u w d (actualStablePowerPiece F d) (forward e) (x.readJet d) (y.readJet d) :=
  transport_columns (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L F) (N := L G) P A f b Q B (C F).covers (C G).covers x.hj l y.hj
    F.prestable.projection G.prestable.projection x.t y.t u hu d

include hu in
theorem iso_adapted [Nontrivial R] {d r s : ℕ}
    {a : SectionBasis U d r} {c : SectionBasis W d s}
    (z : x.Extension h a) (v : y.Extension k c) :
    Jets.Adapted (oldIso j h k e) e (y.image u) (y.image w) a c z.frame v.frame :=
  letI := x.algebra
  letI := y.algebra
  Jets.of_forward (oldIso j h k e) e (x := a) (y := c) (z := z.frame) (v := v.frame)
    y.t y.evaluation y.regular y.evaluation_zero u w (raiseSection G j k) (y.readJet d)
    v.old_val
    (fun i => (raise_forward j h k e (a.val i)).trans (congrArg (forward e) (z.old_val i).symm))
    (fun i => (raise_exact G j k y d _ (raiseSection_grade G j k d _ (c.mem i))).mpr
      ⟨_,c.mem i,rfl⟩)
    v.jet_val
    (fun i => iso_columns j e x y l u hu d i _ (z.frame.mem (Fin.natAdd r i)) (z.jet_val i))

include hu in
theorem iso_transition [Nontrivial R] {a : Triple U} {c : Triple W}
    (z : x.Upgrade h a) (v : y.Upgrade k c) :
    z.triple.transition v.triple e =
      a.transition c (oldIso j h k e) * (y.image w ^ 2 * y.image u) :=
  Jets.transition (oldIso j h k e) e (y.image u) (y.image w)
    (iso_adapted j h k e x y l u hu z.two v.two)
    (iso_adapted j h k e x y l u hu z.three v.three)
    (iso_adapted j h k e x y l u hu z.four v.four)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
