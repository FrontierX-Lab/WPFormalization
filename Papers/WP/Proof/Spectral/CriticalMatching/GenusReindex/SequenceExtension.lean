import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.GenusReindex
open Set Filter
open scoped _root_.Topology

/-- A strictly increasing genus subsequence can be extended off its range by
any genuine background sequence. Both scalar limits are preserved. -/
lemma strictMono_extend_limit (g m m0:ℕ→ℕ)(hg:StrictMono g)
    (r:ℕ→ℕ→ℝ)(c:ℝ)
    (hm:Tendsto (fun i=>r (g i) (m i)) atTop (𝓝 c))
    (h0:Tendsto (fun j=>r j (m0 j)) atTop (𝓝 c)) :
    Tendsto (fun j=>r j (Function.extend g m m0 j)) atTop (𝓝 c):=by
  classical
  rw [Metric.tendsto_nhds] at hm h0 ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hm ε hε)
  obtain ⟨J,hJ⟩:=eventually_atTop.1 (h0 ε hε)
  filter_upwards [eventually_ge_atTop (max J (g N))] with j hj
  by_cases h:∃i,g i=j
  · obtain ⟨i,rfl⟩:=h
    rw [hg.injective.extend_apply m m0 i]
    have hi:N ≤ i:=hg.le_iff_le.mp ((le_max_right J (g N)).trans hj)
    exact hN i hi
  · rw [Function.extend_apply' m m0 j h]
    exact hJ j ((le_max_left J (g N)).trans hj)

/-- The exact integer background needed by the arbitrary-genus extension.
The zero index is irrelevant to the limit, rather than divided by a false
positive square-root assumption. -/
lemma floor_sqrt_critical_ratio (c:ℝ)(hc:0≤c) :
    Tendsto (fun g:ℕ=>(⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c):=by
  have hinv:Tendsto (fun g:ℕ=>(1:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound:∀ᶠg:ℕ in atTop,
      |(⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)/Real.sqrt (g:ℝ)-c|≤1/Real.sqrt (g:ℝ):=by
    filter_upwards [eventually_ge_atTop 1] with g hg
    have hgp:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
    have hs:0<Real.sqrt (g:ℝ):=Real.sqrt_pos.mpr hgp
    have hf:(⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)≤c*Real.sqrt (g:ℝ):=
      Nat.floor_le (mul_nonneg hc (Real.sqrt_nonneg _))
    have hl:=Nat.lt_floor_add_one (c*Real.sqrt (g:ℝ))
    have he:|(⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)-c*Real.sqrt (g:ℝ)|≤1:=by
      rw [abs_of_nonpos (sub_nonpos.mpr hf)]
      linarith
    rw [show (⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)/Real.sqrt (g:ℝ)-c=
      ((⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)-c*Real.sqrt (g:ℝ))/Real.sqrt (g:ℝ) by
        field_simp]
    rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right he hs.le
  have habs:Tendsto (fun g:ℕ=>|(⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)/Real.sqrt (g:ℝ)-c|) atTop (𝓝 0):=
    squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) hbound hinv
  have hd:Tendsto (fun g:ℕ=>(⌊c*Real.sqrt (g:ℝ)⌋₊:ℝ)/Real.sqrt (g:ℝ)-c) atTop (𝓝 0):=
    by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Real.norm_eq_abs] using habs
  simpa only [sub_add_cancel,zero_add] using hd.add_const c

end WP.V5.Stage1.GenusReindex
