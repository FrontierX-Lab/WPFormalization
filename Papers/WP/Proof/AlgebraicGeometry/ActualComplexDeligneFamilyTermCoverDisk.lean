import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermCover

/-! The partition sums to one on every disk where the weighted density is supported. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}

open MeasureTheory

namespace FamilyTerm

variable (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m) (φ : ℝ → ℝ)

local notation "J" T => regular_centre T R hx he hY hZ

open Passage

variable [Smooth (P.curve j x).prestable.projection] {α : Type} [Fintype α]
    (L : α → FamilyTerm P j)
    (hc : ∀ u ∈ E.support, Covered F j (fun i => (L i).bump) Finset.univ u x)
    (T : System F (P.curve j x))

local notation "ht" => regular_centre T R hx he hY hZ
local notation "K" l => Patch.i (System.patch T l)
local notation "a₀" l => Patch.a (System.patch T l)
local notation "ρ" l:max z:max => Passage.Excision.weight E (K l) ((a₀ l) z)
local notation "D₀" l => RegularSlice.disk (ht) l

include hc in
theorem cover_disk (l : Fin T.size) (z : ℂ) (hz : T.weight l l z ≠ 0) (hρ : ρ l z ≠ 0) :
    ∃ i ∈ (Finset.univ : Finset α), (L i).bump.ext ((D₀ l).point z) = 1 := by
  let D := T.patch l
  have h₁ := T.weight_inner l (subset_tsupport _ hz)
  have h₂ := ball_subset_closedBall (ball_subset_ball (T.disk l).small_lt.le h₁)
  have hh := E.orbit_support D.i (D.lands z) (subset_tsupport _ hρ)
  obtain ⟨i, hi, hv⟩ := hc _ hh D.i _ (D.lands z) rfl
    (eqToHom (congrArg (P.curve (F.onIndex D.i)) (D.projects z h₂)) ≫ D.u)
  refine ⟨i, hi, ?_⟩
  rw [RegularSlice.centre_point (R := R) (he := he) (hY := hY) (hZ := hZ) hx T l h₁]
  change (L i).bump.ext (D.disk.point z ≫ _) = 1
  rw [← D.position z h₂]
  exact hv

omit [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [Smooth (P.curve j x).prestable.projection] in
theorem weight_continuous (l : Fin T.size) :
    Continuous (fun z => ρ l z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (((E.smooth (K l)).contDiffAt ((Q _).coordinates.isOpen.mem_nhds
    ((System.patch T l).lands z))).comp z (System.patch T l).smooth.contDiffAt).continuousAt

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
