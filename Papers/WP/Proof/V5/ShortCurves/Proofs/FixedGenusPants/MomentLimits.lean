import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.Integrability
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.BoundaryLimit
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.VolumeRatios

/-! Actual fixed-genus first and second factorial moment limits. The shared
positive leading coefficient depends on the physical window and not genus.
All normal G/H/T/RG/MI/collar inputs refer to the SAME mathematical objects. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.V5.Task2.ShortCurves WP.V5.Stage1.FixedPants
open Filter MeasureTheory
open scoped Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (MI : MirzakhaniIntegration G H T)

include RG C MI in
theorem original_first_moment_limit (g : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hshort : L < 2*Real.arsinh 1) :
    Tendsto (fun n : ℕ =>
      (∫ X : G.Moduli g n (fun _ => 0), (planarCuspCount T X 2 L : ℝ)
        ∂wpProbability G g n) / (n:ℝ)) atTop
      (𝓝 ((WP.xCritical/(2*Real.pi^2)/2)*(pantsBoundaryMass WP.y₀ L/2))) := by
  have hq := (fixed_genus_one_cusp_removal P G g).div_const 2
  have hf := fixed_removal_fraction 1
  have hb := (fixed_genus_box_integral_limit P G g 1 L hL).comp (tendsto_sub_atTop_nat 2)
  have ht := (hq.mul hf).mul hb
  simp only [pow_one, Nat.cast_one, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (7:ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [original_first_moment_eq_cut T RG C MI (by omega : 5 ≤ n) L hshort,
    pantsFirstCutIntegral, dite_eq_left (show 2 ≤ n by omega)]
  have hm : 1+(n-2)=n-1 := by omega
  simp only [hm]
  have hV : WP.volumeModel P g (n-1) ≠ 0 :=
    (WP.diagonal_volume_pos_nonempty P g (n-1) (by omega) (by unfold WP.Stable; omega)).ne'
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

include RG C MI in
theorem original_second_factorial_moment_limit (g : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hshort : L < 2*Real.arsinh 1) :
    Tendsto (fun n : ℕ =>
      (∫ X : G.Moduli g n (fun _ => 0),
        (planarCuspCount T X 2 L : ℝ)*((planarCuspCount T X 2 L : ℝ)-1)
          ∂wpProbability G g n) / (n:ℝ)^2) atTop
      (𝓝 (((WP.xCritical/(2*Real.pi^2)/2)*(pantsBoundaryMass WP.y₀ L/2))^2)) := by
  have hq := (fixed_genus_two_cusp_removal P G g).div_const 4
  have hf := fixed_removal_fraction 2
  have hf' := fixed_removal_fraction 3
  have hb := (fixed_genus_box_integral_limit P G g 2 L hL).comp (tendsto_sub_atTop_nat 4)
  have ht := ((hq.mul hf).mul hf').mul hb
  have ht' : Tendsto (fun n : ℕ =>
      ((n:ℝ)*((n:ℝ)-1)*WP.volumeModel P g (n-2)/WP.volumeModel P g n/4)*
        (((n:ℝ)-2)/(n:ℝ))*(((n:ℝ)-3)/(n:ℝ))*
          (weightedBoxIntegral P g (2+(n-4)) 2 (by omega) L /
            WP.volumeModel P g (2+(n-4)))) atTop
      (𝓝 (((WP.xCritical/(2*Real.pi^2)/2)*(pantsBoundaryMass WP.y₀ L/2))^2)) := by
    convert ht using 1 <;> norm_num
    ring
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop (7:ℕ)] with n hn
  rw [original_second_factorial_moment_eq_cut T RG C MI hn L hshort,
    pantsSecondCutIntegral, dite_eq_left (show 4 ≤ n by omega)]
  have hm : 2+(n-4)=n-2 := by omega
  simp only [hm]
  have hV : WP.volumeModel P g (n-2) ≠ 0 :=
    (WP.diagonal_volume_pos_nonempty P g (n-2) (by omega) (by unfold WP.Stable; omega)).ne'
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

end WP.V5.Stage1.HTMoments
