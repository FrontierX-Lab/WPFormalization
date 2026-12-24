import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionDifference
/-! Summing a convergent divided difference along any analytic pair of inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Finset
open scoped NNReal ENNReal Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (p : FormalMultilinearSeries ℂ E ℂ) (v : E)

theorem sum_identity {x y : E} {t : ℂ} (h : x - y = t • v)
    {a b : ℂ} (hx : HasSum (fun n => p n (fun _ => x)) a)
    (hy : HasSum (fun n => p n (fun _ => y)) b)
    (hc : (x, y) ∈ Metric.eball 0 (quotient p v).radius) :
    a - b = t * (quotient p v).sum (x, y) := by
  have hs := hx.sub hy
  have hzero : p 0 (fun _ => x) = p 0 (fun _ => y) :=
    congrArg _ (funext fun i => Fin.elim0 i)
  have ht : HasSum (fun n => p (n + 1) (fun _ => x) - p (n + 1) (fun _ => y)) (a - b) := by
    rw [hasSum_nat_add_iff (f := fun n => p n (fun _ => x) - p n (fun _ => y)) 1]
    simpa only [sum_range_one, hzero, sub_self, add_zero] using hs
  simp_rw [telescope p v x y t h] at ht
  exact ht.unique (((quotient p v).hasSum hc).mul_left t)

variable {v} {f : E → ℂ} {a : E}

theorem divided {x y : E → E} {g : E → ℂ} (hf : AnalyticAt ℂ f a)
    (hx : AnalyticAt ℂ x a) (hy : AnalyticAt ℂ y a) (hx' : x a = a) (hy' : y a = a)
    (h : ∀ᶠ z in 𝓝 a, x z - y z = g z • v) :
    ∃ u : E → ℂ, AnalyticAt ℂ u a ∧ ∀ᶠ z in 𝓝 a, f (x z) - f (y z) = g z * u z := by
  obtain ⟨q, hq⟩ := hf
  have hr := radius q v hq.radius_pos
  let b (z : E) := (x z - a, y z - a)
  have hb : AnalyticAt ℂ b a := (hx.sub analyticAt_const).prod (hy.sub analyticAt_const)
  have hb' : b a = 0 := by simp [b, hx', hy']
  have ht : AnalyticAt ℂ (quotient q v).sum (b a) := by
    rw [hb']
    exact ⟨_, _, (quotient q v).hasFPowerSeriesOnBall hr⟩
  refine ⟨_, ht.comp hb, ?_⟩
  have h₁ := hx.continuousAt.tendsto
  have h₂ := hy.continuousAt.tendsto
  have h₃ := hb.continuousAt.tendsto
  rw [hx'] at h₁
  rw [hy'] at h₂
  rw [hb'] at h₃
  filter_upwards [h, h₁.eventually hq.eventually_hasSum_sub,
    h₂.eventually hq.eventually_hasSum_sub, h₃.eventually (Metric.eball_mem_nhds _ hr)]
    with z hz hu hw hc
  exact sum_identity q v (by rw [sub_sub_sub_cancel_right, hz]) hu hw hc

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
