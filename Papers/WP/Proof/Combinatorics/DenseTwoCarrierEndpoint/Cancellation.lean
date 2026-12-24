import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Budget
import Papers.WP.Proof.Combinatorics.DenseNonleadingEndpoint.Parameter
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointBoundsProof

set_option autoImplicit false
noncomputable section
open scoped Classical Topology
namespace WP.V5.DenseTwoCarrier
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.ClassifiedWeight

/-- Original connected two-carrier graphs have B2=B1-3/2>=0. -/
theorem two_carrier_cusp_exponent (h0 k sigma u v w p : ℕ) (hp : 1 ≤ p) (hw : 1 ≤ w)
    (hslots : p+u+2*v+2*sigma=k) (hconnected : u+v+w+2 ≤ k-sigma+1) :
    0 ≤ (5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-2)-(sigma:ℝ)-(v:ℝ))/2 ∧
    (5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-2)-(sigma:ℝ)-(v:ℝ))/2 =
      (5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-1)-(sigma:ℝ)-(v:ℝ))/2-3/2 := by
  have hconn : 2 ≤ v+sigma+p := by omega
  have hs : (p:ℝ)+(u:ℝ)+2*(v:ℝ)+2*(sigma:ℝ)=(k:ℝ) := by exact_mod_cast hslots
  have hh : (2:ℝ) ≤ (v:ℝ)+(sigma:ℝ)+(p:ℝ) := by exact_mod_cast hconn
  refine ⟨?_,by ring⟩
  linarith [(Nat.cast_nonneg h0:0 ≤ (h0:ℝ)),(Nat.cast_nonneg v:0 ≤ (v:ℝ)),(Nat.cast_nonneg sigma:0 ≤ (sigma:ℝ))]

/-- The actual two-carrier factor multiplied by g/n has the exact source
endpoint epsilon power. Its constant/cutoff precede ALL g,n; no supplied
endpoint scale or coefficient estimate is a premise. -/
theorem two_carrier_parameter_budget (h0 k sigma u v p a0 : ℕ) (hp : 1 ≤ p)
    (hslots : p+u+2*v+2*sigma=k) :
    ∃ C x0 : ℝ, 0<C ∧ 0<x0 ∧ x0<xCritical ∧ ∀g n : ℕ, 1 ≤ g → 2 ≤ n →
      primitiveSaddleX g n∈Ioo x0 xCritical →
      |sourceParameterFactor h0 k sigma u v 2 a0 (primitiveSaddleX g n)| *(g:ℝ)/(n:ℝ) ≤
        C*Real.rpow (1-primitiveSaddleX g n/xCritical)
          ((5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-2)-(sigma:ℝ)-(v:ℝ))/2) := by
  obtain ⟨K,x1,hK,hx1,hx1c,hF1⟩ :=
    WP.V5.DenseNonleading.one_carrier_parameter_bound h0 k sigma u v p a0 hp hslots
  obtain ⟨c,CZ,z0,hc,_hCZ,hz0,hz0c,hZ⟩ := EndpointAux.plain_bounds
  obtain ⟨b0,_hb0,hb0c,hBudget⟩ := actual_genus_cusp_endpoint_budget
  let x0 : ℝ := max x1 (max z0 b0)
  have hx0 : 0<x0 := hx1.trans_le (le_max_left _ _)
  have hx0c : x0<xCritical := max_lt_iff.mpr ⟨hx1c,max_lt_iff.mpr ⟨hz0c,hb0c⟩⟩
  refine ⟨2*K/c^2,x0,div_pos (by positivity) (sq_pos_of_pos hc),hx0,hx0c,?_⟩
  intro g n hg hn hx
  let x : ℝ := primitiveSaddleX g n
  let eps : ℝ := 1-x/xCritical
  let B1 : ℝ := (5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-1)-(sigma:ℝ)-(v:ℝ))/2
  let B2 : ℝ := (5*(h0:ℝ)+3*((k:ℝ)-(u:ℝ)-2)-(sigma:ℝ)-(v:ℝ))/2
  have hx1' : x∈Ioo x1 xCritical := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1,hx.2⟩
  have hz0' : x∈Ioo z0 xCritical :=
    ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx.1,hx.2⟩
  have hb0' : x∈Ioo b0 xCritical :=
    ⟨lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx.1,hx.2⟩
  have heps : 0<eps := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hF := hF1 x hx1'
  have hbn := hBudget g n hg hn hb0'
  have hZlow : c*Real.rpow eps (5/4:ℝ) ≤ endpointZ x := (hZ x hz0').2.2.1
  have hzpos : 0<endpointZ x := (mul_pos hc (Real.rpow_pos_of_pos heps _)).trans_le hZlow
  have hsquare : c^2*Real.rpow eps (5/2:ℝ) ≤ (endpointZ x)^2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hc.le (Real.rpow_nonneg heps.le _)) hZlow 2
    rw [mul_pow] at hh
    have he : (Real.rpow eps (5/4:ℝ))^2=Real.rpow eps (5/2:ℝ) := by
      rw [pow_two]
      simpa only [show (5/4:ℝ)+(5/4:ℝ)=5/2 by norm_num,Real.rpow_eq_pow] using
        (Real.rpow_add heps (5/4:ℝ) (5/4:ℝ)).symm
    have he' : (eps^(5/4:ℝ))^2=eps^(5/2:ℝ) := by
      simpa only [Real.rpow_eq_pow] using he
    rw [he'] at hh
    simpa only [Real.rpow_eq_pow] using hh
  have hFactor : sourceParameterFactor h0 k sigma u v 2 a0 x =
      sourceParameterFactor h0 k sigma u v 1 a0 x/(endpointZ x)^2 := by
    unfold sourceParameterFactor endpointZ
    simp only [Nat.cast_ofNat,Nat.cast_one]
    have hzRaw : WP.Z (inverseY x)≠0 := hzpos.ne'
    rw [show (2*(h0:ℤ)+(k:ℤ)-2*2+1-(u:ℤ))=
      (2*(h0:ℤ)+(k:ℤ)-2*1+1-(u:ℤ))-2 by ring,zpow_sub₀ hzRaw]
    simp only [zpow_ofNat]
    ring
  have hPower : Real.rpow eps B2*Real.rpow eps (5/2:ℝ)=Real.rpow eps B1*eps := by
    have he : B2+(5/2:ℝ)=B1+1 := by dsimp only [B1,B2];ring
    simpa only [Real.rpow_eq_pow,he] using
      ((Real.rpow_add heps B2 (5/2:ℝ)).symm.trans
        ((congrArg (fun a:ℝ => Real.rpow eps a) he).trans (Real.rpow_add_one heps.ne' B1)))
  have hnr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hRatio : 0 ≤ (g:ℝ)/(n:ℝ) := div_nonneg (Nat.cast_nonneg _) hnr.le
  have hTop : |sourceParameterFactor h0 k sigma u v 1 a0 x| *((g:ℝ)/(n:ℝ)) ≤
      (K*Real.rpow eps B1)*(2*eps) :=
    mul_le_mul hF hbn hRatio (mul_nonneg hK.le (Real.rpow_nonneg heps.le _))
  have hCoefficient : 0 ≤ (2*K/c^2)*Real.rpow eps B2 :=
    mul_nonneg (div_nonneg (show 0 ≤ 2*K by positivity) (sq_nonneg c))
      (Real.rpow_nonneg heps.le _)
  have hBottom := mul_le_mul_of_nonneg_left hsquare hCoefficient
  change |sourceParameterFactor h0 k sigma u v 2 a0 x| *(g:ℝ)/(n:ℝ) ≤
    (2*K/c^2)*Real.rpow eps B2
  rw [hFactor,abs_div,abs_of_pos (sq_pos_of_pos hzpos)]
  rw [show (|sourceParameterFactor h0 k sigma u v 1 a0 x|/(endpointZ x)^2)*(g:ℝ)/(n:ℝ) =
    (|sourceParameterFactor h0 k sigma u v 1 a0 x| *((g:ℝ)/(n:ℝ)))/(endpointZ x)^2 by ring]
  apply (div_le_iff₀ (sq_pos_of_pos hzpos)).mpr
  apply hTop.trans
  calc
    _ = (2*K)*(Real.rpow eps B1*eps) := by ring
    _ = (2*K)*(Real.rpow eps B2*Real.rpow eps (5/2:ℝ)) := by rw [hPower]
    _ = ((2*K/c^2)*Real.rpow eps B2)*(c^2*Real.rpow eps (5/2:ℝ)) := by field_simp [hc.ne']
    _ ≤ _ := hBottom

end WP.V5.DenseTwoCarrier
