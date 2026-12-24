import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassagePoint

/-! A limit of moving comparisons exists over a fixed upper and lower chart. -/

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

theorem limit {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain)
    {I : Type} {l : Ultrafilter I} {u : I → Model e} {v : I → Model d}
    (hu : Tendsto u l (𝓝 y)) (hv : Tendsto v l (𝓝 x))
    (w : I → Point (pullback L M))
    (hw : ∀ᶠ t in (l : Filter I), w t ≫ B = (F i).point (u t) ∧
      w t ≫ V ≫ N = (P j).coordinates.point (v t)) :
    ∃ a : Point (pullback L M), PointLimit w l a ∧ a ≫ B = (F i).point y ∧
      a ≫ V ≫ N = (P j).coordinates.point x := by
  let _ := (P J).affine
  let _ := (P j).affine
  let _ := (A).affine
  let _ := (A).finite
  have hb : PointLimit (fun t => w t ≫ B) l ((F i).point y) := by
    intro r
    apply (((show RegularNear _ y from (F i).regular _ hy).self_of_nhds r
      ).continuousAt.tendsto.comp hu).congr'
    filter_upwards [hw] with t ht
    rw [ht.1]
    rfl
  have hl : PointLimit (fun t => (w t ≫ V) ≫ M) l ((F i).point y ≫ L) := by
    have he : (fun t => (w t ≫ V) ≫ M) = (fun t => (w t ≫ B) ≫ L) := by
      funext t
      rw [Category.assoc,Category.assoc,pullback.condition]
    rw [he]
    exact hb.comp L
  have hn : PointLimit (fun t => (w t ≫ V) ≫ N) l ((P j).coordinates.point x) := by
    intro r
    apply (((show RegularNear _ x from (P j).coordinates.analytic _ hx).self_of_nhds r
      ).continuousAt.tendsto.comp hv).congr'
    filter_upwards [hw] with t ht
    rw [Category.assoc,ht.2]
    rfl
  have ht := finite_pair_limit (W := (A).W) (w := fun t => w t ≫ V)
    (l := l) (x := (F i).point y ≫ L) (y := (P j).coordinates.point x) (A).span.overPair.hom
  rw [(A).span.over_left,(A).span.over_right] at ht
  obtain ⟨c,hc,_,hc'⟩ := ht hl hn
  have hp := finite_pair_limit (w := w) (l := l) (x := (F i).point y) (y := c)
    (𝟙 (pullback L M))
  rw [Category.id_comp,Category.id_comp] at hp
  obtain ⟨a,ha,ha₁,ha₂⟩ := hp hb hc
  exact ⟨a,ha,ha₁,by rw [← Category.assoc,ha₂,hc']⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
