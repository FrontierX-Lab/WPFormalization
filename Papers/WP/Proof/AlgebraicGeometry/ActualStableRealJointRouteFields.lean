import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteAgree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteIdentified
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLocalRoute

/-! Local cutoff fields on the regular part, compatible with arbitrary smooth fibre disks. -/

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

open Deligne Deligne.Symbol Deligne.Split.Vanishing Moving
open Fibre.System System.FrameGauge Moving.FibreIntegral

set_option maxHeartbeats 1750000 in
-- Compare two actual powers and the marked lift simultaneously on the same disk germ.
theorem route_fields [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    (hx : x ∈ (P j).coordinates.domain) (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V₀ : Q.Pairs} (m : Hermitian.Metric (line V₀ 0))
    {k₀ : DetFrames P} {W : NormalWindow k₀ j}
    {B₀ : Type} [CommRing B₀] (D : Symbol.Germ B₀ (k₀ j) (P j).coordinates x)
    (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain) (hreg : F.regularPoint i y hy)
    {w : Point (pullback L M)} (hc : w ≫ V ≫ N = (P j).coordinates.point x)
    (hB : w ≫ B = (F i).point y) :
    ∃ (f : Total → Model e) (H : Total → Point X) (r : Point X → Total)
      (a b : Total → ℝ), f (x,0) = y ∧ H (x,0) = w ≫ place F R i j ∧
      ∀ᶠ z in 𝓝 (x, (0 : ℂ)), AnalyticAt ℂ f z ∧
        System.FamilyGerm (P := P) (j := j) H r z ∧ f z ∈ (Q i).coordinates.domain ∧
        ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z ∧
        ∀ (hz : z.1 ∈ (P j).coordinates.domain)
          (_ : Smooth (P.curve j z.1).prestable.projection) (hv : z.1 ∈ W.domain)
          (T : System F (P.curve j z.1)) (g' t' : Relative.Field (T.familyCover R hz he hY hZ)),
          ReadsAt R hz he hY hZ m T hv g' t' φ →
          ∀ l u, u ∈ closedBall (0 : ℂ) (T.disk l).r →
            H z = (T.disk l).point u ≫ pullback.fst π ((P j).coordinates.point z.1) →
            Nonempty (Q.curve i (f z) ⟶ Q.curve (T.patch l).i ((T.patch l).a u)) ∧
              (u ≠ 0 → a z = g'.val l (z.1,u) ∧ b z = t'.val l (z.1,u)) := by
  let _ := (A).affine
  let _ := (P J).affine
  let _ := D.open_map
  obtain ⟨γ, q, hγ, hq⟩ := local_route F R i j D.p hy hB hc (hW.projects x hw)
  have hh := hq.self_of_nhds
  rw [hγ.at_center] at hh
  have hp := along_route F R i j D.p hc hh (hW.projects x hw)
  have hap : (q y ≫ pullback.snd π D.p) o ∈ apartLocus D.seed.terms := by
    rw [hp]
    exact seed_apart _ _ D.seed
  obtain ⟨t, u, hu, hn, hr₁, hs, _⟩ := fields F R i j D.p γ q m
    hγ.analytic hγ.projects hq hY hZ hy hreg D.seed.terms hap φ hφ hk h₀
  have ha := at_points F R i j D.p γ q m t u hu hn hr₁
  obtain ⟨f,H,r,hf,hg⟩ := route_germ F R i j hx he hY hZ hy hreg hc γ hγ
  have ht := hg.self_of_nhds.1.continuousAt.tendsto
  rw [hf] at ht
  let Φ := field (P := P) i j D.p q m t u
  refine ⟨f,H,r,(φ ∘ Φ (main D.seed.terms)) ∘ f,(φ ∘ Φ (other D.seed.terms)) ∘ f,hf,?_,?_⟩
  · rw [hg.self_of_nhds.2.2,hf,hγ.at_center]
  filter_upwards [hg, ht.eventually hs, ht.eventually ha, ht.eventually hγ.projects,
    ht.eventually hq, ht.eventually ((Q i).coordinates.isOpen.eventually_mem hy)]
    with z hg' hs' ha' hb' hq' hd'
  have hf' : ContDiffAt ℝ ∞ f z := hg'.1.contDiffAt.restrict_scalars ℝ
  refine ⟨hg'.1,hg'.2.1,hd',hs'.1.comp z hf',hs'.2.comp z hf',?_⟩
  intro hz hsm hv T g' t' hread l w' hw' hp'
  have hc' : γ (f z) ≫ V ≫ N = (P j).coordinates.point z.1 := by
    rw [← place_base F R i j, ← Category.assoc, ← hg'.2.2]
    exact hg'.2.1.1.self_of_nhds.2
  have hq₁ := along_route F R i j D.p hc' hq' (hW.projects _ hv)
  rw [hg'.2.2] at hp'
  refine ⟨route_identified F R i j hz he hY hZ hd' hc' hb' (T.patch l) hw' hp',?_⟩
  intro hn'
  exact route_agree F R i j he hY hZ m D q t u hW ha' hq₁ hz hv T hread hw' hn'
    (hq'.symm.trans hp')

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
