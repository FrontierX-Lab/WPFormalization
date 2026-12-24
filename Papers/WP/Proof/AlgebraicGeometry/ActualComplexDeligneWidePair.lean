import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFrameSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyCurvature

/-! The logarithmic truncation may be required to fix an arbitrary bounded interval. -/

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

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))


set_option maxHeartbeats 1400000 in
-- Unfolding moving supports and both metric pullbacks requires extra reduction steps.
theorem wide_pair (B₀ : ℝ) (f g : Fin S.size → Model e → ℝ)
    (hf : S.CompatibleLog R hx he hY hZ m f) (hg : S.CompatibleLog R hx he hY hZ m g)
    (hp : ∀ i z, z ∈ (K i) → InFrame m (I i) (f i) ((L i) (x, z)) ∨
      InFrame m (I i) (g i) ((L i) (x, z)))
    (A : Relative.Curvature (U))
    (hA : ∀ i z, z ∈ (K i) → ∀ u v, coefficients (A.form i) u v (x, z) =
      readMetric m (I i) (L i) (x, z) u v) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      (∀ q : ℝ, ‖q‖ ≤ B₀ → φ =ᶠ[𝓝 q] id) ∧ ∃ s t : Relative.Field (U), (U).Separate s A t ∧
        (∀ i z, z ∈ (K i) → s.val i =ᶠ[𝓝 (x, z)] (φ ∘ f i) ∘ (L i)) ∧
        (∀ i z, z ∈ (K i) → t.val i =ᶠ[𝓝 (x, z)] (φ ∘ g i) ∘ (L i)) := by
  obtain ⟨r, hr⟩ := S.bounded_pair R hx he hY hZ m f g hp
  obtain ⟨φ, hφ, hk, h₀, hc⟩ := Relative.scalar_cutoff (max r (B₀ + 1))
  obtain ⟨s, hs⟩ := S.cut_field R hx he hY hZ m f hf hφ hk h₀
  obtain ⟨t, ht⟩ := S.cut_field R hx he hY hZ m g hg hφ hk h₀
  have hq (q : ℝ) (h : ‖q‖ ≤ B₀) := hc q (h.trans_lt ((lt_add_one B₀).trans_le
    (le_max_right _ _)))
  refine ⟨φ, hφ, hk, h₀, hq, s, t, ?_, hs, ht⟩
  intro i z hz
  have hz' : z ∈ (K i) := ball_subset_closedBall
    (ball_subset_ball (S.disk i).small_lt.le ((S.motion R hx he hY hZ).inner i hz))
  have ha := ((S.patch i).sheet_near R hx he hY hZ hz').1
  rcases hr i z hz' with ⟨h, hb⟩|⟨h, hb⟩
  · left
    intro u v
    rw [hA i z hz']
    exact (h.chosen (hc _ (hb.trans_le (le_max_left _ _)))).pull ha rfl
      (s.smooth i).contDiffAt (hs i z hz') u v
  · right
    intro u v
    rw [hA i z hz']
    exact (h.chosen (hc _ (hb.trans_le (le_max_left _ _)))).pull ha rfl
      (t.smooth i).contDiffAt (ht i z hz') u v

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
