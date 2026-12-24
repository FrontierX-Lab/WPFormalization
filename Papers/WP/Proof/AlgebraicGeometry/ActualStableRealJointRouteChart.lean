import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteRead
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionImmersion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageSmooth

/-! Analytic chart on the smooth locus of the total space and its tangent map. -/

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ

local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "Total" => Model d × ℂ

set_option maxHeartbeats 1100000 in
-- Refine through one affine piece of the common pullback to compute both jets.
theorem route_chart [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    (hx : x ∈ (P j).coordinates.domain)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hreg : F.regularPoint i y hy)
    {w : Point (pullback L M)} (hc : w ≫ V ≫ N = (P j).coordinates.point x)
    (γ : Model e → Point (pullback L M))
    (hγ : letI := (A).affine
          letI := (P J).affine
          PointLift B (F i).point y w γ)
    {b : Model e → Model d}
    (hc' : ∀ᶠ z in 𝓝 y, b z ∈ (P j).coordinates.domain ∧
      γ z ≫ V ≫ N = (P j).coordinates.point (b z)) :
    letI := (A).affine
    letI := (P J).affine
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ X) (_ : IsOpenImmersion u)
      (C : LocalChart (u ≫ π ≫ (P.family j).ground) (d + 1))
      (a : Model e → Model (d + 1)), AnalyticAt ℂ a y ∧
      (∀ᶠ z in 𝓝 y, a z ∈ C.domain ∧ C.point (a z) ≫ u = γ z ≫ place F R i j) ∧
      ∀ v, fderiv ℂ a y v = 0 →
        Jet.point hγ.analytic v ≫ place F R i j = Jet.base ≫ γ y ≫ place F R i j := by
  let _ := (A).affine
  let _ := (P J).affine
  let _ := (G).prestable.lfp
  have hs : (w ≫ place F R i j) o ∈ (π).smoothLocus := by
    have hw : w ≫ B = (F i).point y := by
      rw [← hγ.at_center]
      exact hγ.projects.self_of_nhds
    obtain ⟨l,hl⟩ := evaluate F R i j hy hw hc
    rw [← hl, Scheme.Hom.comp_apply]
    exact (Submersion.fibre_smooth_iff G ((P j).coordinates.point x) _).mp
      (regular_target F i hy hreg l)
  obtain ⟨U,hU,u,hu,C,t,ht,ht'⟩ := Patch.regular_total_chart hx (w ≫ place F R i j)
    (by rw [Category.assoc,place_base,hc]) hs
  obtain ⟨W,hW,l,r,c,hl,hc₀,hd⟩ := Position.immersed_lift (place F R i j) (𝟙 _) u
    hγ.analytic (Eventually.of_forall fun _ => ⟨_,(Category.comp_id _).symm⟩)
    (C.point t) (by rw [hγ.at_center,Category.comp_id, ht'])
  rw [Category.comp_id] at hl
  let s := fun z => c z ≫ r
  have hs₀ : AnalyticPoints s y := hc₀.comp _
  have hs' : ∀ᶠ z in 𝓝 y, s z ≫ u = γ z ≫ place F R i j := by
    filter_upwards [hd] with z hz
    dsimp only [s]
    rw [Category.assoc,← hl,← Category.assoc,hz]
  have hv : s y = C.point t := by
    apply (cancel_mono u).mp
    rw [hs'.self_of_nhds,hγ.at_center,ht']
  have hg : ∀ᶠ z in 𝓝 y, s z ≫ u ≫ π ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hs',hc'] with z hz hz'
    rw [← Category.assoc,hz,Category.assoc,← Category.assoc (place F R i j),place_base,
      ← Category.assoc,hz'.2]
    exact (P j).coordinates.ground_eq hz'.1
  let a := C.read ∘ s
  have ha : AnalyticAt ℂ a y := C.read_analytic hs₀
  have he : ∀ᶠ z in 𝓝 y, a z ∈ C.domain ∧ s z = C.point (a z) := C.recovers hs₀ hg ht hv
  refine ⟨U,hU,u,hu,C,a,ha,?_,?_⟩
  · filter_upwards [he,hs'] with z hz hz'
    exact ⟨hz.1,by rw [← hz.2, hz']⟩
  intro v hv'
  have h := Jet.push hc₀ (C.analytic _ he.self_of_nhds.1) r a ha.differentiableAt rfl
    (he.mono fun _ h => h.2) v
  rw [hv', Jet.point_zero, ← he.self_of_nhds.2] at h
  rw [← Jet.point_comp hc₀ hγ.analytic l hd v, Category.assoc,hl,← Category.assoc,
    h, Category.assoc,hs'.self_of_nhds]

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
