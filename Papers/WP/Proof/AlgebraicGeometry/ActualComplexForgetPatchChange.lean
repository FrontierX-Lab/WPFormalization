import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchCompare

/-! The moving comparison preserves the base parameter and the actual point in a neighborhood. -/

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

namespace Patch

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (E : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H₀" => familyPoint D R hx he hY hZ

local notation "H₁" => familyPoint E R hx he hY hZ
local notation "K₁" => recover E R hx he hY hZ

local notation "T" => bridge D E R hx he hY hZ

def cross (p : Model d × ℂ) : Model d × ℂ := (p.1,((T) p).2)

local notation "N" => cross D E R hx he hY hZ

theorem cross_at {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (h : D.disk.point z = E.disk.point t) :
    (N) (x,z) = (x,t) := by
  rw [cross,D.bridge_at E R hx he hY hZ hz ht h]

theorem cross_near {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (h : D.disk.point z = E.disk.point t) :
    (T) =ᶠ[𝓝 (x,z)] (N) := by
  obtain ⟨ha,hb⟩ := D.bridge_near E R hx he hY hZ hz ht h
  have hT := ha.continuousAt.tendsto
  rw [D.bridge_at E R hx he hY hZ hz ht h] at hT
  have hv (a : ℂ) : ∀ᶠ p in 𝓝 (x,a), p.1 ∈ (P j).coordinates.domain :=
    (continuous_fst.tendsto (x,a)).eventually ((P j).coordinates.isOpen.eventually_mem hx)
  filter_upwards [D.family_base R hx he hY hZ hz,hT.eventually (E.family_base R hx he hY hZ ht),
    hb,hv z,hT.eventually (hv t)] with p h₀ h₁ hb' hp ht'
  refine Prod.ext ((P j).coordinates.injOn ht' hp ?_) rfl
  rw [Function.comp_apply] at hb'
  rw [← h₁,hb',h₀]
  rfl

theorem cross_chart {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (h : D.disk.point z = E.disk.point t) :
    AnalyticAt ℂ (N) (x,z) ∧ (H₁) ∘ (N) =ᶠ[𝓝 (x,z)] (H₀) := by
  obtain ⟨ha,hb⟩ := D.bridge_near E R hx he hY hZ hz ht h
  have hc := D.cross_near E R hx he hY hZ hz ht h
  exact ⟨ha.congr hc,(hc.symm.fun_comp (H₁)).trans hb⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
