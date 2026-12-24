import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticObjects
import Papers.WP.Proof.Analysis.BesselDictionary
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The literal ceil/polynomial/exponential numeric estimate. Only ordinary
actual scalar objects are imported; no public analytic/finite consumer occurs. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.AnalyticClosure
open WP Set Filter Asymptotics
open scoped Topology

lemma actual_cWP_pos : 0<cWP := by
  unfold cWP
  exact div_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) firstJ0Zero_pos))

lemma actual_vWP_pos : 0<vWP := by
  unfold vWP
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos actual_cWP_pos 4)

lemma actual_badTransport_nonnegative (R α ε L:ℝ) : 0≤badTransportMass R α ε L := by
  unfold badTransportMass
  exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (mul_nonneg actual_vWP_pos.le (by positivity))

lemma actual_badTransport_bound (R α ε L:ℝ) (hL:1≤L) :
    badTransportMass R α ε L ≤ ((R/α)^4+2)/vWP*Real.exp (-ε*L) := by
  have hLpos:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hL4:(1:ℝ)≤L^4:=one_le_pow₀ hL
  have hc:((intermediateSize R α L:ℕ):ℝ)≤(R*L/α)^4+1 :=
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤(R*L/α)^4)).le
  have hp:(R*L/α)^4=(R/α)^4*L^4:=by ring
  rw [hp] at hc
  have hn:((intermediateSize R α L:ℕ):ℝ)+1≤((R/α)^4+2)*L^4 := by
    calc
      _≤(R/α)^4*L^4+2:=by linarith
      _≤(R/α)^4*L^4+2*L^4:=by linarith
      _=((R/α)^4+2)*L^4:=by ring
  have hd:0<vWP*L^4:=mul_pos actual_vWP_pos (pow_pos hLpos 4)
  have hf:(((intermediateSize R α L:ℕ):ℝ)+1)/(vWP*L^4)≤((R/α)^4+2)/vWP := by
    apply (div_le_iff₀ hd).mpr
    calc
      _≤((R/α)^4+2)*L^4:=hn
      _=(((R/α)^4+2)/vWP)*(vWP*L^4):=by field_simp [actual_vWP_pos.ne']
  have he:badTransportMass R α ε L=
      ((((intermediateSize R α L:ℕ):ℝ)+1)/(vWP*L^4))*Real.exp (-ε*L):=by
    unfold badTransportMass
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le

theorem actual_bad_transport_numeric (R α ε:ℝ) (hR:0<R)
    (hα:0<α ∧ α<1) (hε:0<ε) :
    (badTransportMass R α ε =O[atTop] (fun L:ℝ=>Real.exp (-ε*L))) ∧
    Tendsto (badTransportMass R α ε) atTop (𝓝 0) := by
  have hO:badTransportMass R α ε =O[atTop] (fun L:ℝ=>Real.exp (-ε*L)) := by
    refine IsBigO.of_bound (((R/α)^4+2)/vWP) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    simpa only [Real.norm_eq_abs,abs_of_nonneg (actual_badTransport_nonnegative R α ε L),
      abs_of_pos (Real.exp_pos _)] using actual_badTransport_bound R α ε L hL
  have ht:Tendsto (fun L:ℝ=>Real.exp (-ε*L)) atTop (𝓝 0) := by
    have h:=Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
    simpa only [Function.comp_def,id_eq,neg_mul] using h
  have hRα:0<R/α:=div_pos hR hα.1
  have hboundpositive:0<((R/α)^4+2)/vWP:=div_pos (by positivity) actual_vWP_pos
  exact ⟨hO,hO.trans_tendsto ht⟩

end WP.V5.Brownian.AnalyticClosure
