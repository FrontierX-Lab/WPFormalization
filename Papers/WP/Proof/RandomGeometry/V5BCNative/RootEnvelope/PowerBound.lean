import Papers.WP.Proof.RandomGeometry.V5BCNative.RootEnvelope.LargestChild

/-! The v5 K^(5/2) uniform local-convolution envelope on the actual child Pi
law. The only tail premise is the pointwise power bound for the FIXED actual
ordinary pi/2 size masses; q/BC identification and root limits are not assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootEnvelope
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw

theorem power_window_bound (m K k : ℕ) (hm : 0 < m) (hK : 0 < K) (hw : m ≤ K*k)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    ordinaryLeafMass k ≤ ENNReal.ofReal
      (C*(K:ℝ)^((3:ℝ)/2)*(m:ℝ)^(-((3:ℝ)/2))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have hcast : (m:ℝ) ≤ (K:ℝ)*(k:ℝ) := by exact_mod_cast hw
  have hdiv : (m:ℝ)/(K:ℝ) ≤ (k:ℝ) := (div_le_iff₀ hKR).mpr (by simpa [mul_comm] using hcast)
  have hr := Real.rpow_le_rpow_of_nonpos (div_pos hmR hKR) hdiv
    (by norm_num : -((3:ℝ)/2) ≤ 0)
  calc
    _ ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))) := hf
    _ ≤ ENNReal.ofReal (C*((m:ℝ)/(K:ℝ))^(-((3:ℝ)/2))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hC)
    _ = _ := by
      congr 1
      rw [Real.div_rpow hmR.le hKR.le,Real.rpow_neg hKR.le,div_inv_eq_mul]
      ring

theorem root_array_power_bound [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (d : RootDecoration) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k, 0 < k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n} ≤
      ENNReal.ofReal (C*(blackPorts d.1:ℝ)^((5:ℝ)/2)*
        ((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2))) := by
  have hm : 0 < n-redBit d.1 := by have := redBit_le_one d.1; omega
  have hK := blackPorts_pos d.1
  have hKR : (0:ℝ) < blackPorts d.1 := by exact_mod_cast hK
  have hb := root_array_size_bound n d
    (ENNReal.ofReal (C*(blackPorts d.1:ℝ)^((3:ℝ)/2)*((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2))))
    (fun k hw => power_window_bound (n-redBit d.1) (blackPorts d.1) k hm hK hw C hC
      (hf k (by
        by_contra h
        have hk : k=0 := by omega
        rw [hk,Nat.mul_zero] at hw
        omega)))
  refine hb.trans_eq ?_
  rw [← ENNReal.ofReal_natCast (blackPorts d.1),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : (blackPorts d.1:ℝ)*(blackPorts d.1:ℝ)^((3:ℝ)/2) =
      (blackPorts d.1:ℝ)^((5:ℝ)/2) := by
    rw [show (5:ℝ)/2=(3:ℝ)/2+1 by norm_num,Real.rpow_add_one hKR.ne']
    ring
  calc
    _ = C*((blackPorts d.1:ℝ)*(blackPorts d.1:ℝ)^((3:ℝ)/2))*
        ((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2)) := by ring
    _ = _ := by rw [hp]

end WP.V5.Brownian.BC.RootEnvelope
