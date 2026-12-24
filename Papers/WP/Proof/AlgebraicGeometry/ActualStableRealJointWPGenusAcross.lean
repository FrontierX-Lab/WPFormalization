import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusVia

/-! Read the two chart transitions on the same family of normalized arcs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped ContDiff Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]


open WP.Geometry.Cohomology Pieces StableMarkedFamilyOver Clutch.Contract
open Tail SepTree.Cutting

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P}
variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "G" => Arrow.branch (Patch.gate D R hx)


local notation "pr₁" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Q.family D.i)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "σ" z:max => LocalChart.point (FramedChart.coordinates (Q D.i)) z
local notation "τ" z:max => LocalChart.point (FramedChart.coordinates (P j)) z

theorem over_pair {T : Scheme.{0}} [IsAffine T] (u : T ⟶ (Q.family D.i).family.prestable.curve)
    {p : E} {a : E → Point T} {t : E → Model e}
    (ha : AnalyticPoints a p) (ht : AnalyticAt ℂ t p) (h₀ : t p ∈ (Q D.i).coordinates.domain)
    (hg : F.onChart D.i (t p) ∈ (G).change.source)
    (hp : ∀ᶠ z in 𝓝 p, a z ≫ u ≫ pr₁ = σ(t z)) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (v : U ⟶ (P.family j).family.prestable.curve)
      (c : E → Point U), AnalyticPoints c p ∧ ∀ᶠ z in 𝓝 p,
        c z ≫ v ≫ pr = τ((G).change (F.onChart D.i (t z))) ∧
        ∀ (hy : t z ∈ (Q D.i).coordinates.domain) (hs : F.onChart D.i (t z) ∈ (G).change.source)
          {w : Model d} (hw : (G).change (F.onChart D.i (t z)) = w)
          (q : Point (Q.curve D.i (t z)).prestable.curve),
          q ≫ pullback.snd pr₁ (σ(t z)) = 𝟙 _ →
          q ≫ pullback.fst pr₁ (σ(t z)) = a z ≫ u →
          q ≫ (F.fixed D.i hy (via D R hx hs hw)).contract ≫
            pullback.fst pr (τ w) = c z ≫ v := by
  let _ := (A).affine
  let _ := (A).left
  let _ := (P J).affine
  obtain ⟨W,hW,l,c,hc,hc'⟩ := contract_stage F D.i u ha ht h₀ hp
  let b := (G).point ∘ F.onChart D.i ∘ t
  have hf := (F.analytic D.i _ h₀).comp ht
  have hb : AnalyticPoints b p := by
    filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually
      ((G).regular _ hg)] with z hz h u'
    exact (h u').comp hz
  have hn := hf.continuousAt.eventually ((G).change.open_source.eventually_mem hg)
  have h : ∀ᶠ z in 𝓝 p, c z ≫ l ≫ (P.family J).family.prestable.projection =
      b z ≫ (A).span.left := by
    filter_upwards [hn,hc'] with z hz h
    exact h.1.trans ((G).left _ hz).symm
  obtain ⟨U,hU,v,f,he,he'⟩ := stage (A).span l hc hb h
  refine ⟨U,hU,v,f,he,?_⟩
  filter_upwards [hn,he',hc'] with z hz hez hcz
  refine ⟨hez.1.trans ((G).right _ hz),?_⟩
  intro hy hs w hw q hq hs'
  let B' := F.fixed D.i hy (𝟙 _)
  have hq' : (q ≫ B'.contract) ≫ (P.curve J (F.onChart D.i (t z))).prestable.projection =
      𝟙 _ := by rw [Category.assoc,B'.over_base]; exact hq
  have hu := hez.2 ((G).left _ hs)
    (show b z ≫ (A).span.right = τ w from by rw [←hw];exact (G).right _ hs)
    (q ≫ B'.contract) hq' (by rw [Category.assoc]; exact hcz.2 hy q hq hs')
  change (q ≫ _ ≫ _ ≫ 𝟙 _) ≫ _ = _ at hu
  simp only [Category.assoc,Category.id_comp] at hu
  exact hu

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
