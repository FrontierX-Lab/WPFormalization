import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreDisk

/-! Closed disks carrying the actual marked projection and the old position equation. -/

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

structure Patch (F : Projection (stableSystem hr) Q P) (C : StableMarkedCurveFamily k g n) where
  disk : Disk C.prestable.projection
  i : Index Z
  x : Model d
  u : P.curve (F.onIndex i) x ⟶ C
  a : ℂ → Model e
  b : Model e → ℂ
  smooth : ContDiff ℝ ∞ a
  lands : ∀ t, a t ∈ (Q i).coordinates.domain
  analytic : ∀ t ∈ closedBall (0 : ℂ) disk.r, AnalyticAt ℂ a t
  inverse : ∀ t ∈ closedBall (0 : ℂ) disk.r, b (a t) = t
  projects : ∀ t ∈ closedBall (0 : ℂ) disk.r, F.onChart i (a t) = x
  position : ∀ t (ht : t ∈ closedBall (0 : ℂ) disk.r),
    F.atPoint i (lands t) (projects t ht) u = disk.point t
  isolated : ∀ t ∈ closedBall (0 : ℂ) disk.r, ∀ s, disk.point t = C.prestable.marks s → t = 0
  read : ∀ t ∈ closedBall (0 : ℂ) disk.r, AnalyticAt ℂ b (a t)
  covers : ∀ t ∈ closedBall (0 : ℂ) disk.r, ∀ᶠ y in 𝓝 (a t), F.onChart i y = x → a (b y) = y

namespace Patch

variable (F : Projection (stableSystem hr) Q P) (C : StableMarkedCurveFamily k g n)

theorem shrink {a : ℂ → Point C.prestable.curve} {r : ℝ} (hr : 0 < r)
    (hi : Set.InjOn a (closedBall (0 : ℂ) r)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, a t = C.prestable.marks s → t = 0 := by
  apply eventually_all.mpr
  intro s
  by_cases h : ∃ t ∈ closedBall (0 : ℂ) r, a t = C.prestable.marks s
  · obtain ⟨t,ht,he⟩ := h
    by_cases hz : t = 0
    · filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz' ha
      exact (hi hz' ht (ha.trans he.symm)).trans hz
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr,isOpen_ne_fun continuous_id
      (continuous_const (y := t)) |>.eventually_mem (Ne.symm hz)] with z hz' hne ha
    exact (hne (hi hz' ht (ha.trans he.symm))).elim
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz' ha
  exact (h ⟨z,hz',ha⟩).elim

variable {F C} (D : Patch F C)

theorem inj : Set.InjOn D.a (closedBall (0 : ℂ) D.disk.r) :=
  fun x hx y hy h => (D.inverse x hx).symm.trans ((congrArg D.b h).trans (D.inverse y hy))

theorem regular {t : ℂ} (ht : t ∈ ball (0 : ℂ) D.disk.r) : deriv D.a t ≠ 0 := by
  have hm := ball_subset_closedBall ht
  have h : D.b ∘ D.a =ᶠ[𝓝 t] id :=
    (isOpen_ball.eventually_mem ht).mono fun z hz => D.inverse z (ball_subset_closedBall hz)
  intro h₀
  have he := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℂ)) 1
  rw [fderiv_comp _ (D.read t hm).differentiableAt (D.analytic t hm).differentiableAt,
    fderiv_id,ContinuousLinearMap.comp_apply,fderiv_apply_one_eq_deriv,h₀,map_zero] at he
  exact zero_ne_one he

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
