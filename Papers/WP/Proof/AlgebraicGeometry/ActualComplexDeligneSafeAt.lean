import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOrbitWindow

/-! At any nodal orbit the flat region misses all the moving sites locally. -/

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

def SafeAt (W : NormalWindow k₀ j) (v : Q.Orbits) (z : Model d) : Prop :=
  ∀ (l : Index Z) (w : Model e) (hw : w ∈ (Q l).coordinates.domain),
    Q.orbit ⟨l,w,hw⟩ = v → F.FibreFlat m l w ∧
      ∀ (hz : z ∈ W.domain) (a : P.curve (F.onIndex l) (F.onChart l w) ⟶ P.curve j z),
        (F.fixed l hw a).point ∉ System.windowSites hz

include R in
theorem safe_at
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hn : ¬ F.regularPoint i y hy) (hf : ∀ᶠ w in 𝓝 y, F.FibreFlat m i w)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain) :
    ∀ᶠ z : Q.Orbits × Model d in 𝓝 (Q.orbit ⟨i,y,hy⟩,x), SafeAt F j m W z.1 z.2 := by
  obtain ⟨U,hU,T,hT,h⟩ := mem_nhds_prod_iff.mp (avoid F R i j hy hn hx hW hw)
  have hu := Projection.orbit_window i S hy (inter_mem hU hf)
  have ht := inter_mem hT ((P j).coordinates.isOpen.mem_nhds hx)
  let p := (Q.orbit ⟨i,y,hy⟩,x)
  filter_upwards [(continuous_fst.tendsto p).eventually hu,
    (continuous_snd.tendsto p).eventually (eventually_mem_set.mpr ht)]
    with z hz hz'
  obtain ⟨u,⟨hu,hf'⟩,h₀,he⟩ := hz
  intro l w ha hl
  obtain ⟨a⟩ := (Q.orbit_eq ⟨l,w,ha⟩ ⟨i,u,h₀⟩).mp (hl.trans he.symm)
  refine ⟨F.flat_transfer l R m ha h₀ a hf',?_⟩
  intro hs b
  obtain ⟨c,hc⟩ := F.fixed_transfer i h₀ ha a.symm b
  rw [← hc]
  exact h (a := (u,z.2)) ⟨hu,hz'.1⟩ h₀ hz'.2 hs c

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
