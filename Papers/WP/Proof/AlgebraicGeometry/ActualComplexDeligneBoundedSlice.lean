import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceHeights
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceResidual

/-! On each bounded germ the two retained scalar cutoffs agree across the slice. -/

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


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "H₀" => cartesianStableFamily G (s x)

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]
    (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))

local notation "J₀" => System.isolatedGauge S R hx p s hs he hY hZ m hS
open Vertical

local notation "H" r => Patch.familyPoint (D r) R hx he hY hZ

theorem bounded_slice (v : PowerPair G) {f : Relative.Field (U S)} {φ : ℝ → ℝ}
    (hf : (J₀).Follows v f φ) {b : ℝ} (hφ : Retains φ b) :
    ∀ᶠ y in 𝓝 x, ∀ (h : S.RegularSlice R hx he hY hZ y)
      (hy : y ∈ (P j).coordinates.domain)
      (hs' : ∀ᶠ a in 𝓝 y, s a ≫ p = (P j).coordinates.point a)
      (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) (hT : T.Isolates (Set.range (P.curve j y).prestable.marks))
      (ψ : ℝ → ℝ) (_ : Retains ψ b) (f' : Relative.Field (T.familyCover R hy he hY hZ)),
      (T.isolatedGauge R hy p s hs' he hY hZ m hT).Follows v f' ψ →
      ∀ i l z, z ∈ (h.sliceChange hy T i l).source →
        (∀ᶠ w in 𝓝 z, ‖(J₀).value v i ((L i) (y, w))‖ < b) →
        restrict y (f.val i) =ᶠ[𝓝 z] restrict y (f'.val l) ∘ (h.sliceChange hy T i l) := by
  have hf₀ : ∀ᶠ y in 𝓝 x, ∀ i z, z ∈ (K i) →
      f.val i (y, z) = φ ((J₀).value v i ((L i) (y, z))) := by
    apply eventually_all.mpr
    intro i
    let b (q : Model d × ℂ) := f.val i q = φ ((J₀).value v i ((L i) q))
    have hu (z : ℂ) (hz : z ∈ (K i)) : ∀ᶠ q in 𝓝 (x,z), b q := hf i z hz
    exact (compact_germ (isCompact_closedBall _ _) hu).mono fun _ hw z hz => (hw z hz).self_of_nhds
  filter_upwards [hf₀,S.reads_slice R hx p s hs he hY hZ m hS v] with y h₀ hr
  intro h hy hs' hY' T hT ψ hψ f' hf' i l z hz hb
  let δ := h.sliceChange hy T i l
  apply punctured_germ δ hz (restrict y (f.val i)) (restrict y (f'.val l))
  · exact (f.smooth i).continuous.comp (continuous_const.prodMk continuous_id)
  · exact (f'.smooth l).continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hb,δ.open_source.eventually_mem hz] with u hb' hu
  intro hn
  have hu' := ((h.source hy T i l).mp hu).1
  have hi : u ∈ (K i) := ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hu')
  obtain ⟨hw,heq⟩ := h.transfer hy T i l hu
  have hw' := ball_subset_closedBall (ball_subset_ball (T.disk l).small_lt.le hw)
  have he' := ReadsSlice.value S R hx p s hs he hY hZ m hS hy hs' T hT v
    (hr i u hi) hw' hn heq
  rw [restrict,restrict,h₀ i u hi,(hf' l _ hw').self_of_nhds]
  simp only [Function.comp_apply,(T.patch l).sheet_at R hy he hY hZ hw',← he']
  exact (hφ _ hb'.le).eq_of_nhds.trans (hψ _ hb'.le).eq_of_nhds.symm

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
