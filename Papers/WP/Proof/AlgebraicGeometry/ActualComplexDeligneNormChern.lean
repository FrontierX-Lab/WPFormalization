import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalProjection

/-! Compute the determinant Chern form from a local scalar potential and a holomorphic unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

namespace NormGerm

variable (m : Hermitian.Metric (detLine R k)) (i : Index Y)
    {a : Model d → ℂ} {f : Model d → ℝ}

theorem form (hx : x ∈ (diagram R).chart i)
    (ha : ∀ᶠ z in 𝓝 x, AnalyticAt ℂ a z ∧ a z ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, m.normSq i z = Real.exp (f z) / Complex.normSq (a z)) :
    Hermitian.form (fun z => Real.exp (f z)) =ᶠ[𝓝 x] fun z =>
      Hermitian.form (m.normSq i) z + complexLineGaugeForm a z := by
  filter_upwards [ha,he.eventually_nhds,((diagram R).chartOpen i).eventually_mem hx]
    with z hz he' hd
  have hs := (m.smooth i).contDiffAt (((diagram R).chartOpen i).mem_nhds hd)
  have h := Hermitian.change (h := fun t => Real.exp (f t)) (k := m.normSq i)
    (f := id) differentiableAt_id hz.1.differentiableAt hz.2
    (hs.differentiableAt (by simp)) (m.positive _ _ hd) (by
      filter_upwards [he',hz.1.continuousAt.eventually_ne hz.2] with t ht hn
      rw [id_eq,ht]
      exact (mul_div_cancel₀ _ (Complex.normSq_pos.mpr hn).ne').symm)
  rw [h,fderiv_id]
  rfl

theorem chern (hx : x ∈ (diagram R).chart i)
    (ha : ∀ᶠ z in 𝓝 x, AnalyticAt ℂ a z ∧ a z ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, m.normSq i z = Real.exp (f z) / Complex.normSq (a z)) :
    realLineChernForm (Hermitian.form (m.normSq i)) x =
      realLineChernForm (Hermitian.form (fun z => Real.exp (f z))) x := by
  have hs := Hermitian.smooth ((m.smooth i).contDiffAt
    (((diagram R).chartOpen i).mem_nhds hx)) (m.positive _ _ hx)
  obtain ⟨hc,h₀⟩ := ha.self_of_nhds
  have hg : ContDiffAt ℝ ∞ a x := (hc.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hγ := (contDiffAt_complexLineGaugeForm hg h₀).differentiableAt (by simp)
  unfold realLineChernForm
  rw [(form m i hx ha he).extDeriv_eq,extDeriv_fun_add (hs.differentiableAt (by simp)) hγ,
    extDeriv_complexLineGaugeForm_eq_zero _ (hg.of_le (by simp)) h₀,add_zero]

end NormGerm
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
