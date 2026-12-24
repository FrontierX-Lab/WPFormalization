import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneVerticalPartial

/-! An analytic branch of simple zeros preserving the entire base coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {x : E}

variable [CompleteSpace E]

theorem branch_zero (hf : AnalyticAt ℂ f (x, 0)) (h₀ : f (x, 0) = 0)
    (hd : deriv (fun z => f (x, z)) 0 ≠ 0) :
    ∃ q : E → ℂ, AnalyticAt ℂ q x ∧ q x = 0 ∧ ∀ᶠ y in 𝓝 x, f (y, q y) = 0 := by
  let a := (x, (0 : ℂ))
  let L := fderiv ℂ f a
  let v := (L (0, 1))⁻¹ • ((0, 1) : E × ℂ)
  have hn : L (0, 1) ≠ 0 := by exact (vertical hf).symm ▸ hd
  have hv : L v = 1 := by
    simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hv' : v.1 = 0 := by simp [v]
  let T (w : E × ℂ) := w + (f w - L (w - a)) • v
  have he : T a = a := by simp [T, a, h₀]
  have hL : AnalyticAt ℂ (fun w => L (w - a)) a :=
    (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have ha : AnalyticAt ℂ T a := analyticAt_id.add ((hf.sub hL).smul analyticAt_const)
  have hId := hasStrictFDerivAt_id (𝕜 := ℂ) a
  have hD : HasStrictFDerivAt (fun w => L (w - a)) L a :=
    L.hasStrictFDerivAt.comp a (hId.sub_const a)
  have ht : HasStrictFDerivAt T (ContinuousLinearMap.id ℂ (E × ℂ)) a := by
    have hh : HasStrictFDerivAt f L a := hf.hasStrictFDerivAt
    convert hId.add ((hh.sub hD).smul_const v) using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro w
    simp
  obtain ⟨U, hu, hu', _, hr⟩ := inverse ha he ht
  let b (y : E) : E × ℂ := (y, 0)
  let V (y : E) := b y - L (b y - a) • v
  have hb : AnalyticAt ℂ b x := analyticAt_id.prod analyticAt_const
  have hV : AnalyticAt ℂ V x :=
    hb.sub (((L.analyticAt _).comp (hb.sub analyticAt_const)).smul analyticAt_const)
  have hx : V x = a := by
    change a - L (a - a) • v = a
    simp
  refine ⟨fun y => (U (V y)).2, analyticAt_snd.comp (hu.comp_of_eq hV hx), ?_, ?_⟩
  · change (U (V x)).2 = 0
    rw [hx, hu']
  have hq := hV.continuousAt.tendsto
  rw [hx] at hq
  have key (w : E × ℂ) : L (T w - a) = f w := by
    simp only [T, map_sub, map_add, map_smul, hv, smul_eq_mul]
    ring
  filter_upwards [hq.eventually hr] with y hy
  have h₁ : (U (V y)).1 = y := by
    simpa [T, V, b, hv'] using congrArg Prod.fst hy
  rw [show (y, (U (V y)).2) = U (V y) from Prod.ext h₁.symm rfl]
  have hh := key (U (V y))
  rw [hy] at hh
  rw [← hh]
  change L ((b y - L (b y - a) • v) - a) = 0
  rw [sub_right_comm, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
