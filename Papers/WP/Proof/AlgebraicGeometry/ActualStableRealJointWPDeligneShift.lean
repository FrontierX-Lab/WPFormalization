import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneSharedFrame

/-! Uniformly wide cutoffs realize the anomaly on the log ratio of two actual metrics. -/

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

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m n' : Hermitian.Metric (line B l))


local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ


open StableReal.Joint.Physical.Liouville
open StableReal.Joint.Physical.Boundary.Variation
open Relative.Density

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

open Plane MeasureTheory

def shiftEnergy (A D : Relative.Curvature (U)) :=
  ∑ i, ∫ z, (U).weight i i (x, z) * (S.logRatio R hx he hY hZ m n' i z *
    (A.vertical x i z + D.vertical x i z))

theorem shifted_height
    {A D : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) (hd : S.Framed R hx he hY hZ n' D)
    (f g t v : Fin S.size → Model e → ℝ)
    (hp : ∀ i z, z ∈ (K i) →
      Twin m n' (I i) (f i) (t i) ((L i) (x, z)) ∨
      Twin m n' (I i) (g i) (v i) ((L i) (x, z))) :
    ∃ r : ℝ, ∀ η : ℝ → ℝ, Retains η r → ∀ a b c d : Relative.Field (U),
      (∀ i z, z ∈ (K i) → a.val i =ᶠ[𝓝 (x, z)] (η ∘ f i) ∘ (L i)) →
      (∀ i z, z ∈ (K i) → b.val i =ᶠ[𝓝 (x, z)] (η ∘ g i) ∘ (L i)) →
      (∀ i z, z ∈ (K i) → c.val i =ᶠ[𝓝 (x, z)] (η ∘ t i) ∘ (L i)) →
      (∀ i z, z ∈ (K i) → d.val i =ᶠ[𝓝 (x, z)] (η ∘ v i) ∘ (L i)) →
        (Display.full c D d).potential x = (Display.full a A b).potential x +
          S.shiftEnergy R hx he hY hZ m n' A D := by
  obtain ⟨r, hr⟩ := S.twin_bound R hx he hY hZ m n' f g t v hp
  obtain ⟨u, hu, hΔ⟩ := S.ratio_field R hx he hY hZ m n' ha hd
  have hk (i z) (h : (U).weight i i (x, z) ≠ 0) : z ∈ (K i) :=
    ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le
      ((S.motion R hx he hY hZ).inner i (subset_closure (show (x, z) ∈ Function.support
        ((U).weight i i) from h))))
  refine ⟨r, ?_⟩
  intro η hη a b c d hf hg ht hv
  have hh (i z) (hz : z ∈ (K i)) {p q : Model e → ℝ} {s t : Relative.Field (U)}
      (h : CloseTwin m n' (I i) p q r ((L i) (x, z)))
      (hs : s.val i =ᶠ[𝓝 (x, z)] (η ∘ p) ∘ (L i))
      (ht : t.val i =ᶠ[𝓝 (x, z)] (η ∘ q) ∘ (L i)) :
      t.val i (x, z) = s.val i (x, z) + u.val i z := by
    rw [hs.self_of_nhds, ht.self_of_nhds, hu i z hz]
    simp only [Function.comp_apply]
    rw [(hη _ h.2.1.le).self_of_nhds, (hη _ h.2.2.le).self_of_nhds]
    exact h.1.2.2.self_of_nhds
  rw [display_change a b c d A D u (fun i z _ => hΔ i z)]
  · unfold shiftEnergy
    apply congrArg ((Display.full a A b).potential x + ·)
    apply Finset.sum_congr rfl
    intro i _
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    by_cases h : (U).weight i i (x, z) = 0
    · rw [h, zero_mul, zero_mul]
    rw [hu i z (hk i z h)]
  · intro i z h
    have hz := hk i z h
    rcases hr i z hz with h₁ | h₂
    · exact Or.inl (hh i z hz (s := a) (t := c) h₁ (hf i z hz) (ht i z hz))
    exact Or.inr ((S.residual_germ R hx he hY hZ n' hd c hz hη h₂.1.2.1 h₂.2.2
      (hv i z hz)).self_of_nhds.2)
  intro i z h
  have hz := hk i z h
  rcases hr i z hz with h₁ | h₂
  · exact Or.inr ((S.residual_germ R hx he hY hZ m ha b hz hη h₁.1.1 h₁.2.1
      (hf i z hz)).self_of_nhds.2)
  exact Or.inl (hh i z hz (s := b) (t := d) h₂ (hg i z hz) (hv i z hz))

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
