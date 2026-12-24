import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSafeAt

/-! Uniform exclusion around the full nodal locus on the compact orbit space. -/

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

open Deligne Deligne.Symbol Moving

variable {x₀ : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
    {R₀ : Type} [CommRing R₀] {D : Symbol.Germ R₀ (k₀ j) (P j).coordinates x₀}

open Moving.FibreIntegral.Relative
variable [∀ t, LocallyOfFiniteType (Z t).ground] {S : Q.Pairs} (m : Hermitian.Metric (line S 0))

include R in
theorem safe_tube [CompactSpace Q.Orbits]
    (hf : ∀ l y (hy : y ∈ (Q l).coordinates.domain),
      Q.orbit ⟨l, y, hy⟩ ∈ F.nodeLocus → ∀ᶠ w in 𝓝 y, F.FibreFlat m l w)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain) :
    ∃ U V₁ : Set Q.Orbits, IsOpen U ∧ IsOpen V₁ ∧ F.nodeLocus ⊆ U ∧ closure U ⊆ V₁ ∧
      ∀ᶠ z in 𝓝 x, ∀ v ∈ V₁, SafeAt F j m W v z := by
  let _ := orbit_hausdorff S
  let O := {p : Q.Orbits × Model d | SafeAt F j m W p.1 p.2}
  have hO : F.nodeLocus ×ˢ ({x} : Set (Model d)) ⊆ interior O := by
    rintro ⟨v,z⟩ ⟨hv,hz⟩
    change z = x at hz
    subst z
    obtain ⟨⟨l, y, hy⟩,rfl⟩ := Q.orbit_surjective v
    exact mem_interior_iff_mem_nhds.mpr (safe_at F R l j m hy
      ((F.mem_nodeLocus l hy).mp hv) (hf l y hy hv) hx hW hw)
  obtain ⟨V₁,T,hV,hT,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma F.closed_nodeLocus.isCompact isCompact_singleton isOpen_interior hO
  obtain ⟨U,hu,hn,hc⟩ := normal_exists_closure_subset F.closed_nodeLocus hV h₁
  refine ⟨U,V₁,hu,hV,hn,hc,?_⟩
  filter_upwards [hT.eventually_mem (h₂ (Set.mem_singleton x))] with z hz v hv
  exact interior_subset (h₃ (a := (v,z)) ⟨hv,hz⟩)

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
