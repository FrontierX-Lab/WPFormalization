import Papers.WP.Proof.Local.Joint.SourceBundle
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology
namespace WP.V5.Local.ParabolicMean

def physicalArea (g n : ℕ) : ℝ := 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))
def cuspCoefficient (g n : ℕ) : ℝ := (n:ℝ)/physicalArea g n
def cuspProportion (g n : ℕ) : ℝ := (n:ℝ)/(2*(g:ℝ)+(n:ℝ))

theorem physicalArea_pos (g n : ℕ) (hs : WP.Stable g n) : 0<physicalArea g n := by
  have h : (2:ℝ)<2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)

theorem coefficient_eq_proportion (g n : ℕ) (hs : WP.Stable g n) :
    cuspCoefficient g n=cuspProportion g n/(2*Real.pi*(1-2/(2*(g:ℝ)+(n:ℝ)))) := by
  have h : (2:ℝ)<2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
  unfold cuspCoefficient cuspProportion physicalArea
  have hT : 2*(g:ℝ)+(n:ℝ)≠0 := by linarith
  have hA : 2*(g:ℝ)-2+(n:ℝ)≠0 := by linarith
  have hD : 1-2/(2*(g:ℝ)+(n:ℝ))≠0 := by
    apply ne_of_gt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  field_simp
  ring

/-- Unified genuine compactified-density normalization. Cusp proportion and
actual complexity growth include genus-zero sequences; the coefficient
limit itself is a CONCLUSION, never a premise or source field. -/
theorem coefficient_tendsto_of_proportion (g n : ℕ → ℕ)
    (hs : ∀ k,WP.Stable (g k) (n k)) (rho : ℝ)
    (hT : Tendsto (fun k => 2*g k+n k) atTop atTop)
    (hp : Tendsto (fun k => cuspProportion (g k) (n k)) atTop (𝓝 rho)) :
    Tendsto (fun k => cuspCoefficient (g k) (n k)) atTop (𝓝 (rho/(2*Real.pi))) := by
  have ht : Tendsto (fun k => 2*(g k:ℝ)+(n k:ℝ)) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp hT
  have hi : Tendsto (fun k => 2/(2*(g k:ℝ)+(n k:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,div_eq_mul_inv,Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).const_mul 2
  have hd : Tendsto (fun k => 2*Real.pi*(1-2/(2*(g k:ℝ)+(n k:ℝ)))) atTop (𝓝 (2*Real.pi)) := by
    simpa only [sub_zero,mul_one] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hi).const_mul (2*Real.pi)
  have hlim := hp.div hd (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  change Tendsto (fun k => cuspProportion (g k) (n k)/(2*Real.pi*(1-2/(2*(g k:ℝ)+(n k:ℝ))))) atTop _ at hlim
  simpa only [←coefficient_eq_proportion _ _ (hs _)] using hlim

/-- Original finite/zero density n/g, with g→∞. No division convention at
g=0 is used in the eventual algebra, and n=0 is permitted. -/
theorem proportion_tendsto_finite_density (g n : ℕ → ℕ) (lam : ℝ) (hlam : 0≤lam)
    (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun k => (n k:ℝ)/(g k:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun k => cuspProportion (g k) (n k)) atTop (𝓝 (lam/(2+lam))) := by
  have hden : Tendsto (fun k => 2+(n k:ℝ)/(g k:ℝ)) atTop (𝓝 (2+lam)) :=
    tendsto_const_nhds.add hd
  have hlim := hd.div hden (by linarith : 2+lam≠0)
  apply hlim.congr'
  have hev : ∀ᶠ k in atTop,1≤g k := hg.eventually (eventually_ge_atTop 1)
  filter_upwards [hev] with k hk
  have hgp : (0:ℝ)<g k := by exact_mod_cast (show 0<g k by omega)
  have hT : 2*(g k:ℝ)+(n k:ℝ)≠0 := ne_of_gt (by positivity)
  have hD : 2+(n k:ℝ)/(g k:ℝ)≠0 := ne_of_gt (by positivity)
  change ((n k:ℝ)/(g k:ℝ))/(2+(n k:ℝ)/(g k:ℝ))=(n k:ℝ)/(2*(g k:ℝ)+(n k:ℝ))
  field_simp [ne_of_gt hgp,hT,hD]

theorem coefficient_tendsto_finite_density (g n : ℕ → ℕ)
    (hs : ∀ k,WP.Stable (g k) (n k)) (lam : ℝ) (hlam : 0≤lam)
    (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun k => (n k:ℝ)/(g k:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun k => cuspCoefficient (g k) (n k)) atTop
      (𝓝 (lam/(2*Real.pi*(2+lam)))) := by
  have hT : Tendsto (fun k => 2*g k+n k) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega) hg
  have h := coefficient_tendsto_of_proportion g n hs (lam/(2+lam)) hT
    (proportion_tendsto_finite_density g n lam hlam hg hd)
  convert h using 1
  congr 1
  simp only [div_div]
  congr 1
  ring

/-- Infinity endpoint in its genuine cusp-proportion/complexity form,
retaining genus-zero sequences. It is not encoded by real n/0. -/
theorem coefficient_tendsto_infinite_proportion (g n : ℕ → ℕ)
    (hs : ∀ k,WP.Stable (g k) (n k))
    (hT : Tendsto (fun k => 2*g k+n k) atTop atTop)
    (hp : Tendsto (fun k => cuspProportion (g k) (n k)) atTop (𝓝 1)) :
    Tendsto (fun k => cuspCoefficient (g k) (n k)) atTop (𝓝 (1/(2*Real.pi))) :=
  coefficient_tendsto_of_proportion g n hs 1 hT hp

end WP.V5.Local.ParabolicMean
