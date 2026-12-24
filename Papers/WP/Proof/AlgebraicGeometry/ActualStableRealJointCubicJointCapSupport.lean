import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapClosed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferTags

/-! The iterated pullback is zero near the incompatible section uniformly in the cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

theorem local_zero {i : J₁} {x : V₁} (hx : x ∈ (Y₁).chart i) {t : Fin n}
    (hn : (sectionAt hr t).coord i x ≠ 0) :
    ∀ᶠ p : ℝ × V₁ in 𝓝 (0, x), 0 < p.1 → (localized hr t p.1).curvature.val i p.2 = 0 := by
  let w := exceptionWeight (baseCover hr) (cover hr) (markedProjection hr) t
  have hc := (w.smooth_sq (sectionAt hr t) i).continuousOn.continuousAt
    (((Y₁).chartOpen i).mem_nhds hx)
  have he : ∀ᶠ p : ℝ × V₁ in 𝓝 (0, x), p.1 / 2 < w.squared (sectionAt hr t) i p.2 :=
    (continuousAt_fst.div_const 2).eventually_lt
      (show ContinuousAt (fun p : ℝ × V₁ => w.squared (sectionAt hr t) i p.2) (0,x)
        from hc.tendsto.comp (continuousAt_snd (p := ((0 : ℝ),x))).tendsto)
      (by simpa using w.positive_sq (sectionAt hr t) hx hn)
  filter_upwards [he, continuousAt_snd.eventually (((Y₁).chartOpen _).eventually_mem hx)]
    with p hp hy hε
  exact not_ne_iff.mp fun h => hp.not_ge (supported hr t hε hy h)

def upper (w : (Y₁).closedForms 2) : (Y₂).closedForms 2 := (M₁).closed 2 ((T₁) w)

def wrong (t : Fin n) (ε : ℝ) : (Y₂).closedForms 2 :=
  (SW) (upper hr (cotangentForm (localized hr t ε)))

theorem wrong_zero {i : J₂} {x : V₂} (hx : x ∈ (Y₂).chart i)
    {t u : Fin n} (htu : t ≠ u) (hz : (sectionAt h₁ t.succ).coord i x = 0) :
    ∀ᶠ p : ℝ × V₂ in 𝓝 (0, x), 0 < p.1 → (wrong hr u p.1).val.val i p.2 = 0 := by
  obtain ⟨j,f,hf⟩ := across_exists (arrows h₁) (atlas h₂) h₂ (swapFresh n) hx
  have h := hf.self_of_nhds
  let j' := (M₁).onIndex j
  let v := (M₁).onChart j
  have hv : ContinuousAt v (f x) := ((M₁).smooth j).continuousOn.continuousAt
    (((Y₂).chartOpen j).mem_nhds h.2.1)
  have hy : v (f x) ∈ (realDiagram (comparisons h₁)).chart j' := (M₁).mapsChart j h.2.1
  obtain ⟨l,b,hb⟩ := path_to (inside hr) hy
  have hb' := hb.self_of_nhds
  have hn := transferred_disjoint hr hx h.2.1 htu hz h.2.2.self_of_nhds.some
    hb'.2.1 hb'.2.2.self_of_nhds.some
  have hu : ContinuousAt (fun p : ℝ × V₂ => v (f p.2)) (0,x) :=
    hv.tendsto.comp (h.1.continuousAt.tendsto.comp
      (continuousAt_snd (p := ((0 : ℝ),x))).tendsto)
  have he : ContinuousAt (fun p : ℝ × V₂ => (p.1, b (v (f p.2)))) (0,x) :=
    continuousAt_fst.prodMk (hb'.1.continuousAt.tendsto.comp hu.tendsto)
  filter_upwards [continuousAt_snd.eventually (((Y₂).chartOpen _).eventually_mem hx),
    continuousAt_snd.eventually hf, hu.eventually hb,
    he.eventually (local_zero hr hb'.2.1 hn)] with p hp hf' hb'' hl hε
  let w := cotangentForm (localized hr u p.1)
  change movedValue (arrows h₁) (atlas h₂) h₂ (swapFresh n) (upper hr w).val i p.2 = 0
  rw [moved_read _ _ _ _ _ hp hf', upper, LocalMap.closed_apply _ _ _ _ hf'.2.1]
  have hw : ((T₁) w).val.val j' (v (f p.2)) = 0 := by
    change Transfer.value (inside hr) w.val j' (v (f p.2)) = 0
    rw [value_read (inside hr) w.val ((M₁).mapsChart j hf'.2.1) hb'']
    have hz' : w.val.val l (b (v (f p.2))) = 0 := hl hε
    rw [hz']
    rfl
  change ((((T₁) w).val.val j' (v (f p.2))).compContinuousLinearMap _).compContinuousLinearMap _ = 0
  rw [hw]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
