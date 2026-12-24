import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.CentralMass
import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.RadiusTransfer

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.BottomTilt
open Set Filter WP.Coefficients
open scoped Topology

theorem bottom_tilted_mass_lower_proof :
    ∃ c₀ c C : ℝ,0<c₀ ∧ c₀<1 ∧ 0<c ∧ 0<C ∧
      ∃ G : ℕ,∀ g : ℕ,G≤g → 1≤g → ∀ k : ℕ,
        (k:ℝ)≤c₀*g → k≤3*g-2 →
        c/Real.sqrt (g:ℝ)*Real.exp (-C*((k:ℝ)+1)^2/g)≤
          tiltedKernelMass (r 0) (complexity g 1) (3*g-2-k) := by
  obtain ⟨c,hc,G,hG2,hcentral⟩ := actual_bottom_center_mass
  obtain ⟨B,hB,htransfer⟩ := actual_radius_transfer
  refine ⟨1/4,c,B,by norm_num,by norm_num,hc,hB,G,?_⟩
  intro g hg hg1 k hkg hk
  have hg2 : 2≤g := hG2.trans hg
  have hkg' : (k:ℝ)≤(g:ℝ)/4 := by nlinarith
  let h : ℕ := complexity g 1
  let m : ℕ := 3*g-2-k
  let ν : ℝ := (m:ℝ)/(h:ℝ)
  let z : ℝ := saddleZeta ν
  have hν : ν∈Icc (1:ℝ) (3/2) := (bottom_mean_and_displacement g k hg2 hkg' hk).1
  have hzfull := (saddleZeta_spec ν ⟨by linarith [hν.1],hν.2⟩).1
  have hzp : 0<z := saddleZeta_pos ν (by linarith [hν.1]) hν.2
  have hh : 0<h := by dsimp [h,complexity];omega
  have hhR : 0<(h:ℝ) := by exact_mod_cast hh
  have hμ : unscaledMean z=ν := (saddleZeta_spec ν ⟨by linarith [hν.1],hν.2⟩).2
  have hm : (m:ℝ)=(h:ℝ)*unscaledMean z := by rw [hμ];dsimp [ν];field_simp
  have hlow : c/Real.sqrt (g:ℝ)≤tiltedKernelMass z h m := hcentral g hg k hkg' hk
  have hpm : 0≤tiltedKernelMass z h m := (tiltedKernelMass_pos z hzp hzfull.2 h m hh).le
  have hrate : (h:ℝ)*B*(3/2-unscaledMean z)^2≤B*((k:ℝ)+1)^2/g := by
    rw [hμ]
    exact bottom_rate_function_bound g k hg1 hk B hB.le
  have hExp : Real.exp (-B*((k:ℝ)+1)^2/g)≤Real.exp (-((h:ℝ)*B*(3/2-unscaledMean z)^2)) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul,neg_div] using neg_le_neg hrate
  calc
    _≤tiltedKernelMass z h m*Real.exp (-((h:ℝ)*B*(3/2-unscaledMean z)^2)) :=
      mul_le_mul hlow hExp (Real.exp_pos _).le hpm
    _≤_ := htransfer h m hh z hzp hzfull.2 hm

end WP.V5.CoefficientsVolume.BottomTilt
