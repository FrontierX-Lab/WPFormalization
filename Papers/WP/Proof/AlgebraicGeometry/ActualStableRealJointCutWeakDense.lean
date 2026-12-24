import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakKernel

/-! Extension of signed flux identities from regular charts by continuity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {x : RealModel d} {Q A B T : RealModel d → Alt d 2} {θ : RealModel d → Alt d 1}
    {μ : RealModel d → ℝ} {ζ : RealModel d → RealModel d →L[ℝ] ℝ}

theorem boundary_continuous (hq : Differentials Q 0 x) (hb : Differentials B 0 x)
    (ht : Differentials θ T x) (hz : ContinuousAt ζ x) :
    ContinuousAt (fun y => boundaryFlux (Q y) (B y) (θ y) (ζ y)) x := by
  cases d with
  | zero => exact (continuousAt_const (y := (0 : ℝ)))
  | succ j =>
    let V := RealModel (j + 1)
    let R := Alt (j + 1) (2 * j + 1)
    let Y := ContinuousLinearMap.smulRightL ℝ V R
    let L := alternatizeUncurryFinCLM (n := 2 * j + 1) ℝ V ℝ
    let e := Pi.basisFun ℝ (Fin (2 * j + 1 + 1))
    let w := ContinuousAlternatingMap.apply ℝ V ℝ e
    have hc := (Y.continuous.continuousAt.comp hz).clm_apply ((hq.crossed hb ht j).1)
    exact (w.continuous.continuousAt.comp (L.continuous.continuousAt.comp hc)).div_const _

theorem frequent_eq {f g : E → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∃ᶠ y in 𝓝 x, f y = g y) : f x = g x := by
  by_contra hn
  obtain ⟨_, he, hh⟩ := (h.and_eventually
    ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hn))).exists
  exact hh (sub_eq_zero.mpr he)

def Direction (Q B T : Alt d 2) (θ η : Alt d 1) (ν : E →L[ℝ] ℝ) (u : ℝ) :=
  ∃ τ, θ ![τ] = 1 ∧ η ![τ] = u ∧ (∀ v, Q ![τ, v] = -ν v) ∧ (∀ v, B ![τ, v] = 0) ∧
    ∀ v, T ![τ, v] = 0

variable {η : RealModel d → Alt d 1} {p : ℝ → ℝ}

theorem direction_boundary {Q B T : Alt d 2} {η θ : Alt d 1} {ν : E →L[ℝ] ℝ} {u : ℝ}
    (h : Direction Q B T θ η ν u) :
    boundaryFlux Q B η ν = u * boundaryFlux Q B θ ν := by
  obtain ⟨τ, hτ, hη, hQ, hB, _⟩ := h
  have hu : ν τ = 0 := by
    have hv := swap_pair Q τ τ
    rw [hQ] at hv
    linarith
  unfold boundaryFlux
  rw [flux_angular _ _ _ θ _ τ hτ hu, hη]
  · intro v hv
    rw [hQ, hv, neg_zero]
  · intro v _
    rw [add_sub_cancel, hB]

theorem dense_contraction (hq : Differentials Q 0 x) (hb : Differentials B 0 x)
    (ht : Differentials θ T x) (ha : Differentials η A x)
    (hm : ContDiffAt ℝ 1 μ x) (hp : Continuous p)
    (h : ∃ᶠ y in 𝓝 x, Direction (Q y) (B y) (T y) (θ y) (η y)
      (fderiv ℝ μ y) (p (μ y))) :
    boundaryFlux (Q x) (B x) (η x) (fderiv ℝ μ x) =
      p (μ x) * boundaryFlux (Q x) (B x) (θ x) (fderiv ℝ μ x) := by
  have hd := hm.continuousAt_fderiv one_ne_zero
  exact frequent_eq (boundary_continuous hq hb ha hd)
    ((hp.continuousAt.comp hm.continuousAt).mul (boundary_continuous hq hb ht hd))
    (h.mono fun _ hy => direction_boundary hy)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
