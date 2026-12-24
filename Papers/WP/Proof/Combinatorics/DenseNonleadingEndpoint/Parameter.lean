import Papers.WP.Proof.Coefficients.ClassifiedWeight.CompactPower
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointProof

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
namespace WP.V5.DenseNonleading
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.ClassifiedWeight

/-- The original one-carrier endpoint exponent is nonnegative. The stable
slot count is produced by the outside profile, not a supplied estimate. -/
theorem one_carrier_cusp_exponent (h0 k sigma u v p : ℕ) (hp : 1≤p)
    (hslots : p+u+2*v+2*sigma=k) :
    0≤((5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-1)-(sigma:ℝ)-(v:ℝ))/2) ∧
    ((5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-1)-(sigma:ℝ)-(v:ℝ))/2) =
      (5/2:ℝ)*(((h0+sigma:ℕ):ℝ)+(v:ℝ))+(3/2:ℝ)*((p:ℝ)-1) := by
  have hs : (p:ℝ)+(u:ℝ)+2*(v:ℝ)+2*(sigma:ℝ)=(k:ℝ) := by exact_mod_cast hslots
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp
  have he : ((5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-1)-(sigma:ℝ)-(v:ℝ))/2) =
      (5/2:ℝ)*(((h0+sigma:ℕ):ℝ)+(v:ℝ))+(3/2:ℝ)*((p:ℝ)-1) := by
    push_cast
    linarith
  refine ⟨?_,he⟩
  rw [he]
  positivity

/-- True endpoint bound on the exact existing physical parameter factor.
The power B is exactly the source c=1 value, with no negative epsilon loss.
Only the already proved original R.11 is used. -/
theorem one_carrier_parameter_bound (h0 k sigma u v p a0 : ℕ) (hp : 1≤p)
    (hslots : p+u+2*v+2*sigma=k) :
    ∃ C x0 : ℝ, 0<C ∧ 0<x0 ∧ x0<xCritical ∧ ∀x∈Ioo x0 xCritical,
      |sourceParameterFactor h0 k sigma u v 1 a0 x| ≤
        C*Real.rpow (1-x/xCritical)
          ((5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-1)-(sigma:ℝ)-(v:ℝ))/2) := by
  obtain ⟨K,x0,hK,hx0,hx0c,hEndpoint⟩ := cusp_penalty_endpoint_proved
  have hc : ContinuousOn (fun x:ℝ => x^((a0:ℤ)-1)) (Icc x0 xCritical) :=
    (continuousOn_zpow₀ _).mono (fun x hx => (hx0.trans_le hx.1).ne')
  obtain ⟨Z0,hZ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let Z : ℝ := max 1 Z0
  have hZ : 0<Z := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Z*K^((h0+sigma)+k),x0,mul_pos hZ (pow_pos hK _),hx0,hx0c,?_⟩
  intro x hx
  have hs : (p:ℝ)+(u:ℝ)+2*(v:ℝ)+2*(sigma:ℝ)=(k:ℝ) := by exact_mod_cast hslots
  have hz : ((2*((h0+sigma)+v)+p-1:ℕ):ℤ) =
      2*(h0:ℤ)+(k:ℤ)-2*(1:ℤ)+1-(u:ℤ) := by omega
  have he : (((k:ℝ)-2*(sigma:ℝ)-(u:ℝ)-2*(v:ℝ)-1)/2)=((p:ℝ)-1)/2 := by linarith
  have hb := hEndpoint x hx (h0+sigma) v p k hp (by omega)
  have hpw : |x^((a0:ℤ)-1)|≤Z := (hZ0 x ⟨hx.1.le,hx.2.le⟩).trans (le_max_right _ _)
  have hxmem : x∈Ico (0:ℝ) xCritical := ⟨(hx0.trans hx.1).le,hx.2⟩
  have hpos : 0≤endpointZ x^(2*((h0+sigma)+v)+p-1)*Real.rpow (endpointRho x) (((p:ℝ)-1)/2) := by
    exact mul_nonneg (pow_nonneg (WP.Analysis.marked_Z_pos _ (inverseY_branch x hxmem).1).le _)
      (Real.rpow_nonneg (r_pos _ (inverseY_branch x hxmem).1).le _)
  have hd : sourceParameterFactor h0 k sigma u v 1 a0 x =
      x^((a0:ℤ)-1)*(endpointZ x^(2*((h0+sigma)+v)+p-1)*
        Real.rpow (endpointRho x) (((p:ℝ)-1)/2)) := by
    unfold sourceParameterFactor endpointZ endpointRho
    simp only [Nat.cast_one]
    rw [he,←hz,zpow_natCast,mul_assoc]
  rw [hd,abs_mul,abs_of_nonneg hpos]
  have hh := mul_le_mul hpw hb hpos hZ.le
  rw [←(one_carrier_cusp_exponent h0 k sigma u v p hp hslots).2] at hh
  exact hh.trans_eq (by ring)

end WP.V5.DenseNonleading
