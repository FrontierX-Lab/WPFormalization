import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkCritical
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSmoothOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchReindex

/-! Detect the contraction locus in the old moving family on an ambient open. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest


local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F D.i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Adjunction

local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁

variable {N : Type} [CommRing N]


variable [Smooth (P.curve j x).prestable.projection]

set_option maxHeartbeats 1350000 in
-- Identify both fibre marks after projecting to the same original universal family.
theorem critical_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    letI := reduced_piece Q D.i
    ∀ᶠ v in 𝓝 (D.a z),
      critical (drop hr Q₁) ((Q D.i).coordinates.point v) ↔
        ∃ i, (t) v = ((t) v ≫ (G).prestable.projection) ≫ (G).prestable.marks i := by
  let _ := reduced_piece Q D.i
  have ht := (D.ambient_analytic R hx hz).continuousAt.tendsto
  rw [D.ambient_at R hx hz] at ht
  have hu := (continuous_fst.tendsto (x,z)).comp ht
  filter_upwards [D.lifted_near R hx p s hs hz, D.passage R hx hz,
    (Q D.i).coordinates.isOpen.eventually_mem (D.lands z), hu.eventually hs,
    hu.eventually (smooth_near hx inferInstance)] with v hv hl hy hb hh
  let y := (D.ambient R hx v).1
  let _ : Smooth (P.curve j y).prestable.projection := hh.2
  obtain ⟨u,he⟩ := D.transported R hx hy hl.1 hl.2 (p := y) rfl
  let B' := F.fixed D.i hy u
  refine (LocalRead.critical_iff B' ((Q D.i).frames 0)).trans ?_
  refine exists_congr fun i => ?_
  refine (B'.point_eq_iff i).symm.trans ?_
  let q := (P j).coordinates.point y
  have hm : (P.curve j y).prestable.marks i ≫ pullback.fst pr q =
      q ≫ (P.family j).family.prestable.marks i := pullback.lift_fst _ _ _
  have hs' : ((t) v ≫ σ) ≫ (G).prestable.marks i ≫ ρ =
      q ≫ (P.family j).family.prestable.marks i := by
    rw [hv.2]
    change s y ≫ pullback.lift _ _ _ ≫ _ = _
    rw [pullback.lift_fst, ← Category.assoc, show s y ≫ p = q from hb]
  have hp : B'.point ≫ pullback.fst pr q = (t) v ≫ ρ := he.trans hv.1.symm
  constructor
  · intro h
    apply pullback.hom_ext
    · rw [← hp, h, hm, Category.assoc]
      exact hs'.symm
    rw [Category.assoc, show (G).prestable.marks i ≫ σ = 𝟙 _ from (G).prestable.section_eq i,
      Category.comp_id]
    rfl
  · intro h
    apply pullback.hom_ext
    · rw [hp, h, Category.assoc, hm]
      exact hs'
    exact B'.section_eq.trans ((P.curve j y).prestable.section_eq i).symm

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
