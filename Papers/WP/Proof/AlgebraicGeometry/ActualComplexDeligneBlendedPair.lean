import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBlendedFirst

/-! A change in the scalar cutoff preserves the weighted integral under local bounds. -/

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



open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))


open Relative.Density

open MeasureTheory

local notation "val₀" g:max A:max f:max => Slice.value (Display.slice (Display.full g A f) x)

theorem weighted_second (w g f f' : Relative.Field (U)) (A : Relative.Curvature (U))
    (h : ∀ i z, (U).weight i i (x, z) ≠ 0 → w.val i (x, z) ≠ 0 →
      ((Display.full g A f).slice x).residual i z ≠ 0 → f'.val i (x, z) = f.val i (x, z)) :
    S.weighted R hx he hY hZ w g A f' = S.weighted R hx he hY hZ w g A f := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : (U).weight i i (x, z) = 0
  · rw [hz,mul_zero,zero_mul,zero_mul]
  by_cases hw : w.val i (x, z) = 0
  · rw [hw,zero_mul,zero_mul,zero_mul]
  congr 1
  unfold Slice.value
  by_cases ht : ((Display.full g A f).slice x).residual i z = 0
  · have ht' : ((Display.full g A f').slice x).residual i z = 0 := ht
    rw [ht,ht',mul_zero,mul_zero]
    rfl
  have heq : ((Display.full g A f').slice x).second i z =
      ((Display.full g A f).slice x).second i z := h i z hz hw ht
  rw [heq]
  rfl

theorem weighted_pair (w g g' f f' : Relative.Field (U)) (A : Relative.Curvature (U))
    (h : ∀ i z, (U).weight i i (x, z) ≠ 0 →
      restrict x (w.val i) =ᶠ[𝓝 z] 0 ∨
      (restrict x (g.val i) =ᶠ[𝓝 z] restrict x (g'.val i) ∧ f.val i (x, z) = f'.val i (x, z)) ∨
      (restrict x (w.val i) =ᶠ[𝓝 z] 1 ∧
        ((g.val i (x, z) = g'.val i (x, z) ∧ ((Display.full g' A f).slice x).residual i z = 0) ∨
        (f.val i (x, z) = f'.val i (x, z) ∧ ((Display.full f A g).slice x).residual i z = 0)))) :
    S.weighted R hx he hY hZ w g' A f' = S.weighted R hx he hY hZ w g A f := by
  refine (S.weighted_second R hx he hY hZ w g' f f' A ?_).trans
    (S.weighted_first R hx he hY hZ w g g' f A ?_ ?_)
  · intro i z hu hw hn
    rcases h i z hu with ht|⟨_,ht⟩|⟨_,⟨_,ht⟩|⟨ht,_⟩⟩
    · exact (hw ht.self_of_nhds).elim
    · exact ht.symm
    · exact (hn ht).elim
    · exact ht.symm
  · intro i z hu hw hn
    rcases h i z hu with ht|⟨ht,_⟩|⟨_,⟨ht,_⟩|⟨_,ht⟩⟩
    · exact (hw ht.self_of_nhds).elim
    · exact ht.self_of_nhds.symm
    · exact ht.symm
    · exact (hn ht).elim
  intro i z hu
  rcases h i z hu with ht|⟨ht,_⟩|⟨ht,_⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inr ht)
  · exact Or.inr (Or.inl ht)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
