import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafLiouville

/-! Analytic base coordinates for the old marked sections in arbitrary moving sheets. -/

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
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)


omit [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
include hx in
theorem mark_in_chart {M : Scheme.{0}} [IsAffine M]
    (m : M ⟶ (P.family j).family.prestable.curve) [IsOpenImmersion m]
    (A : LocalChart (m ≫ pr ≫ (P.family j).ground) (d + 1))
    {b : Model (d + 1)} (hb : b ∈ A.domain)
    (t : Fin n) (he : (coords).point x ≫ (mark) t = A.point b ≫ m) :
    ∃ f : Model d → Model (d + 1), AnalyticAt ℂ f x ∧ f x = b ∧
      ∀ᶠ y in 𝓝 x, A.point (f y) ≫ m = (coords).point y ≫ (mark) t := by
  let _ := (P j).affine
  obtain ⟨W, hW, l, r, c, hl, hc, hw⟩ :=
    Position.immersed_lift ((mark) t) (𝟙 _) m ((coords).analytic x hx)
      (Eventually.of_forall fun _ => ⟨_, (Category.comp_id _).symm⟩)
      (A.point b) (by rw [Category.comp_id]; exact he)
  rw [Category.comp_id] at hl
  let p := fun y => c y ≫ r
  have hp : AnalyticPoints p x := hc.comp r
  have hv : ∀ᶠ y in 𝓝 x, p y ≫ m = (coords).point y ≫ (mark) t := by
    filter_upwards [hw] with y hy
    rw [show p y = c y ≫ r from rfl, Category.assoc, ← hl, ← Category.assoc, hy]
  have hg : ∀ᶠ y in 𝓝 x, p y ≫ m ≫ pr ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hv, (coords).isOpen.eventually_mem hx] with y hy hy'
    rw [← Category.assoc, hy, Category.assoc, ← Category.assoc ((mark) t),
      (P.family j).family.prestable.section_eq t, Category.id_comp]
    exact (coords).ground_eq hy'
  have h₀ : p x = A.point b := (cancel_mono m).mp (hv.self_of_nhds.trans he)
  refine ⟨fun y => A.read (p y), A.read_analytic hp, ?_, ?_⟩
  · change A.read (p x) = b
    rw [h₀, A.read_point hb]
  filter_upwards [A.recovers hp hg hb h₀, hv] with y hy hy'
  rw [← hy.2, hy']

include R hx he hY hZ in
theorem section_location (i : Fin S.size) (t : Fin n)
    (hm : (S.disk i).point 0 = (P.curve j x).prestable.marks t) :
    ∃ σ : Model d → ℂ, AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, (H i) (y, σ y) = (coords).point y ≫ (mark) t) ∧
      ∀ᶠ q in 𝓝 (x, (0 : ℂ)), (H i) q = (coords).point q.1 ≫ (mark) t → q.2 = σ q.1 := by
  have hz : (0 : ℂ) ∈ closedBall 0 (S.disk i).r := mem_closedBall_self (S.disk i).pos.le
  have h := (S.family_germ R hx he hY hZ i hz).self_of_nhds
  obtain ⟨hd, hr', M, hM, m, hmo, A, p, hp, _, hd', hc⟩ := h
  have ht : (coords).point x ≫ (mark) t = A.point (p (x, 0)) ≫ m := by
    rw [hc.self_of_nhds.2, (S.patch i).family_at R hx he hY hZ hz]
    change _ = (S.disk i).point 0 ≫ _
    rw [hm]
    exact (pullback.lift_fst _ _ _).symm
  obtain ⟨f, hf, hf', he'⟩ := mark_in_chart hx m A hc.self_of_nhds.1 t ht
  let b := p.symm ∘ f
  have hb : AnalyticAt ℂ b x := by
    apply AnalyticAt.comp _ hf
    rw [hf']
    exact hd'
  have hb' : b x = (x, 0) := by rw [show b x = p.symm (f x) from rfl, hf', p.left_inv hp]
  have hbt := hb.continuousAt.tendsto
  rw [hb'] at hbt
  have hf₀ : f x ∈ p.target := by rw [hf']; exact p.map_source hp
  have hs : ∀ᶠ y in 𝓝 x, (H i) (b y) = (coords).point y ≫ (mark) t ∧ (b y).1 = y := by
    filter_upwards [he', hbt.eventually hc, hbt.eventually hd, (coords).isOpen.eventually_mem hx,
      hf.continuousAt.eventually (p.open_target.eventually_mem hf₀)] with y hy hh hu hy' hv
    have h₁ : (H i) (b y) = (coords).point y ≫ (mark) t := by
      rw [← hh.2, show p (b y) = f y from p.right_inv hv, hy]
    refine ⟨h₁, (coords).injOn hu.1 hy' ?_⟩
    rw [← hu.2, h₁, Category.assoc, (P.family j).family.prestable.section_eq t]
    exact Category.comp_id _
  refine ⟨Prod.snd ∘ b, analyticAt_snd.comp hb, congrArg Prod.snd hb', ?_, ?_⟩
  · filter_upwards [hs] with y hy
    have hq : (y, (b y).2) = b y := Prod.ext hy.2.symm rfl
    exact (congrArg (H i) hq).trans hy.1
  filter_upwards [hr', (continuous_fst.tendsto (x, (0 : ℂ))).eventually
    (hs.and (hbt.eventually hr'))] with q hq hq' heq
  change q.2 = (b q.1).2
  apply congrArg Prod.snd
  exact (hq.symm.trans (congrArg ((S.patch i).recover R hx he hY hZ) (heq.trans
    hq'.1.1.symm))).trans hq'.2
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
