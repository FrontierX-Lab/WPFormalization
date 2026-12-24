import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLimit

/-! Uniform openness for every comparison over a pair of chart points. -/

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

theorem near_open {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain)
    (U : (G).prestable.curve.Opens)
    (ha : ∀ w : Point (pullback L M), w ≫ B = (F i).point y →
      w ≫ V ≫ N = (P j).coordinates.point x → (w ≫ place F R i j) o ∈ U) :
    ∀ᶠ z : Model e × Model d in 𝓝 (y,x), ∀ w : Point (pullback L M),
      w ≫ B = (F i).point z.1 → w ≫ V ≫ N = (P j).coordinates.point z.2 →
      (w ≫ place F R i j) o ∈ U := by
  classical
  let _ := (P J).affine
  let _ := (A).affine
  by_contra hn
  have ht := not_eventually.mp hn
  simp only [not_forall,exists_prop] at ht
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr ht)
  choose w hw using hu
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : Tendsto u l (𝓝 (y,x)) := hu'.mono_left (Ultrafilter.of_le _)
  obtain ⟨a,hlim,hb,hc⟩ := limit F R i j hy hx hl.fst_nhds hl.snd_nhds w
    (Eventually.of_forall fun t => ⟨(hw t).1,(hw t).2.1⟩)
  let T := place F R i j ⁻¹ᵁ U
  have hm : Set.range a ⊆ Set.range T.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (o)]
    exact ha a hb hc
  obtain ⟨b,_,he⟩ := hlim.open_lift T.ι (IsOpenImmersion.lift_fac T.ι _ hm)
  obtain ⟨t,ht'⟩ := he.exists
  apply (hw t).2.2
  rw [← ht']
  exact (b t o).property

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
