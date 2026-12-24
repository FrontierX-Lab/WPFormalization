import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDiagonal

/-! Read the actual contraction section and identify all its zeros on the ambient chart. -/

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


open WP.Geometry.ModuleHomSheaf.UnitPullback
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable [Smooth (P.curve j x).prestable.projection]

set_option maxHeartbeats 1200000 in
-- Compare a section on the affine spectrum with the landing chart and evaluate its jets.
theorem scalar_numerator {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (r : pt N ⟶ (F D.i).chart.W) (a : pt N ⟶ pullback pr p)
    (I : letI := reduced_piece Q D.i
      (Pbk (r ≫ L₁)).obj (conormal (mark hr Q₁)) ≅ (Pbk a).obj K₁)
    (E : (Pbk a).obj K₁ ≅ unit (pt N))
    (b : Model e → Point (pt N)) (hb : AnalyticPoints b (D.a z))
    (h : ∀ᶠ v in 𝓝 (D.a z), b v ≫ r = (F D.i).point v) :
    let f := fun v => complexPointEval (b v)
      (LocalRead.scalar (hr := hr) D.i (r ≫ L₁) a I E)
    D.Numerator (D.a z) f ∧
      ∀ᶠ v in 𝓝 (D.a z), f v = 0 ↔
        ∃ i, (t) v = ((t) v ≫ (G).prestable.projection) ≫ (G).prestable.marks i := by
  let _ := reduced_piece Q D.i
  let c := LocalRead.scalar (hr := hr) D.i (r ≫ L₁) a I E
  refine ⟨⟨pt N,inferInstance,b,r,c,hb,h,Eventually.of_forall fun _ => rfl,?_⟩,?_⟩
  · intro u hu
    rw [Category.assoc]
    exact (LocalRead.scalar_zero (hr := hr) D.i (r ≫ L₁) a I E u).mp hu
  filter_upwards [D.critical_near R hx p s hs hz,h,
    (Q D.i).coordinates.isOpen.eventually_mem (D.lands z)] with v hv hr' hy
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  have he : complexPointEval (b v) c = 0 ↔ (b v).appTop c = 0 := by
    change e.hom ((b v).appTop c) = 0 ↔ _
    rw [← map_zero e.hom.hom]
    exact (ConcreteCategory.bijective_of_isIso e.hom).1.eq_iff
  refine he.trans ((LocalRead.scalar_zero (hr := hr) D.i (r ≫ L₁) a I E (b v)).trans ?_)
  rw [← Category.assoc, hr', (F D.i).left _ hy]
  exact hv

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
