import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMatchGerms
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneClearNear

/-! Uniformly preserve one section along the analytic tracks of a disjoint divisor. -/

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
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ

namespace FrameGauge

variable {S R hx p s hs he hY hZ m}
    (H : FrameGauge S R hx p s hs he hY hZ m)
    {z : ℂ}

local notation "u" => Deligne.Split.Vanishing.reading


variable [IsOpenImmersion p]
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ


local notation "C₀" => Pieces.curve P j x
local notation "B₀" i => Patch.familyPoint (D i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

open Plane

local notation "raw₀" g₁:max q:max i:max =>
  Plane.raw (g₁ i) (coefficient H (PowerPair.cubic q) i) (coefficient H (PowerPair.quad q) i)

def ClearTracks {a b : ℕ} {A₀ : Cut (C₀) a b} {L₁ : Labels S A₀}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) (q : PowerPair G)
    (g₁ : Fin S.size → Model d × ℂ → ℝ) (y : Model d) (r b : ℝ) : Prop :=
  ∀ i, Clear (g₁ (L₁.index i)) (H.coefficient q.cubic (L₁.index i))
    (H.coefficient q.quad (L₁.index i)) (J.root i) y r b

theorem clear_tracks {a b : ℕ} {A₀ : Cut (C₀) a b} {L₁ : Labels S A₀}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) (q : PowerPair G)
    {a' b' : ℕ} {X₀ : Triple (C₀)} (C : Data X₀ a' b')
    (hc : Presents hs.self_of_nhds q C) (ha : Apart C.cubic A₀) (hb : Apart C.quad A₀)
    {g₁ : Fin S.size → Model d × ℂ → ℝ} (hg : ∀ i, Continuous (g₁ i)) :
    ∃ T b₀ : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, H.ClearTracks J q g₁ y T b₀ := by
  have h₁ := (H.along_root J q.cubic).self_of_nhds
  have h₂ := (H.along_root J q.quad).self_of_nhds
  simp only [J.origin] at h₁ h₂
  have hs' (i : Fin b) :
      ∃ T b₀ : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x,
        Clear (g₁ (L₁.index i)) (H.coefficient q.cubic (L₁.index i))
          (H.coefficient q.quad (L₁.index i)) (J.root i) y T b₀ := by
    let r := L₁.index i
    have hz := mem_closedBall_self (x := (0 : ℂ)) (S.disk r).pos.le
    have hp : (L₁.place i).point ≫ pullback.fst pr ((P j).coordinates.point x) =
        (B₀ r) (x, 0) := by
      rw [(D r).family_at R hx he hY hZ hz]
      exact congrArg (fun z => z ≫ pullback.fst _ _) (L₁.centre i).symm
    obtain ⟨hn,ht⟩ := (H.near_nonzero r).self_of_nhds hs.self_of_nhds (L₁.place i) hp C q hc ha hb
    exact clear_near (hg _) (J.analytic i).continuousAt (J.origin i) (h₁ i) (h₂ i) hn ht
  choose T B hT hB using hs'
  obtain ⟨b₀,hb₀⟩ := (Set.finite_range B).bddAbove
  have hh : ∀ᶠ t₀ in 𝓝[>] (0 : ℝ), ∀ i, t₀ ≤ T i :=
    eventually_all.mpr fun i => (eventually_le_nhds (hT i)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t₀ in 𝓝[>] (0 : ℝ), 0 < t₀ := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hp.and hh).exists
  refine ⟨r,b₀,hr,?_⟩
  filter_upwards [eventually_all.mpr hB] with y hy i
  exact (hy i).mono (hr' i) (hb₀ (Set.mem_range_self i))

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
