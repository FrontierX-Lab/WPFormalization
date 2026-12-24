import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySeries

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume.PlanarCap
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open scoped Topology

def capLengths (j : ℕ) (L : ℝ) : Fin (j+3)→ℝ :=
  fun i => if i.val=j+2 then L else 0

def capCoefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ) (j : ℕ) : ℝ :=
  wpVolume G 0 (j+3) (capLengths j L)/((2*Real.pi^2)^j*((j+2).factorial:ℝ))

def capTerm (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (capCoefficient P G L j:ℂ)*z^(j+2)

lemma cap_length_sum (j : ℕ) (L : ℝ) : (∑ i,capLengths j L i)=L := by
  classical
  let t : Fin (j+3) := ⟨j+2,by omega⟩
  rw [Finset.sum_eq_single t]
  · simp [capLengths,t]
  · intro i _ hit
    have hi : i.val≠j+2 := by intro he;apply hit;exact Fin.ext he
    simp [capLengths,hi]
  · simp

lemma cap_coefficient_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ) (j : ℕ) :
    0≤capCoefficient P G L j := by unfold capCoefficient wpVolume;positivity

lemma cap_coefficient_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) (j : ℕ) :
    capCoefficient P G L j≤Real.exp (L/2)*primitivePlanarWeight P (j+2) := by
  have hLs : ∀ i,0≤capLengths j L i := by intro i;unfold capLengths;split_ifs <;>positivity
  have hh := wpVolume_genus_zero_boundary_upper_proof P G (j+3) (by omega) _ hLs
  rw [cap_length_sum] at hh
  have hs : Stable 0 (j+3) := by unfold Stable;omega
  rw [Geometry.cuspVolume_eq_volumeModel P G 0 (j+3) hs] at hh
  have hden : 0<(2*Real.pi^2)^j*((j+2).factorial:ℝ) := by positivity
  unfold capCoefficient primitivePlanarWeight
  simp only [show j+2+1=j+3 by omega,show j+2-2=j by omega]
  convert div_le_div_of_nonneg_right hh hden.le using 1
  ring

lemma cap_coefficient_zero (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (j : ℕ) :
    capCoefficient P G 0 j=primitivePlanarWeight P (j+2) := by
  have hLs : capLengths j 0=(fun _ => 0) := by funext i;simp [capLengths]
  unfold capCoefficient primitivePlanarWeight
  rw [hLs,show wpVolume G 0 (j+3) (fun _ => 0)=cuspVolume G 0 (j+3) from rfl,
    Geometry.cuspVolume_eq_volumeModel P G 0 (j+3) (by unfold Stable;omega)]
  simp only [show j+2+1=j+3 by omega,show j+2-2=j by omega]
  ring

lemma planarCapSeries_eq_tsum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ) (z : ℂ) :
    planarCapSeries P G L z=∑' j : ℕ,capTerm P G L j z := by
  apply tsum_congr
  intro j
  unfold capTerm capCoefficient capLengths
  push_cast
  ring

lemma cap_term_norm_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L L₀ R : ℝ) (hL : L∈Icc (0:ℝ) L₀) (_hR : 0≤R)
    (j : ℕ) (z : ℂ) (hz : ‖z‖≤R) :
    ‖capTerm P G L j z‖≤Real.exp (L₀/2)*primitivePlanarWeight P (j+2)*R^(j+2) := by
  rw [capTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cap_coefficient_nonneg P G L j),norm_pow]
  have hcoef : capCoefficient P G L j≤Real.exp (L₀/2)*primitivePlanarWeight P (j+2) :=
    (cap_coefficient_upper P G L hL.1 j).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hL.2])) (primitive_planar_weight_nonneg P j))
  exact mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg z) hz _) (pow_nonneg (norm_nonneg z) _)
    (mul_nonneg (Real.exp_pos _).le (primitive_planar_weight_nonneg P j))

lemma cap_majorant_summable (P : PsiTheory) (L₀ R : ℝ) (hR : R∈Icc (0:ℝ) xCritical) :
    Summable (fun j : ℕ => Real.exp (L₀/2)*primitivePlanarWeight P (j+2)*R^(j+2)) := by
  have hh := ((primitive_planar_type_tail_summable P 0 R hR).mul_right (R^2)).mul_left (Real.exp (L₀/2))
  convert hh using 1
  funext j
  simp only [Nat.add_zero,pow_add]
  ring

end WP.V5.CoefficientsVolume.PlanarCap
