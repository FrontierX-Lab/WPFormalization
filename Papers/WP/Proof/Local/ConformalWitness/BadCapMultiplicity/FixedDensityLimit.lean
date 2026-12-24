import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.PrelimitDensity
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.IntegratedDensityBound
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.DensityLimit

/-! The original (X.2) per-area fixed-type prelimit density, locally uniform
in the physical waist length. No term-summed approximation is used. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Classical Topology
universe u v

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.RandomGeometry WP.V5.CoefficientsVolume.PlanarCap
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.CompactCapRoot WP.V5.Local.ParabolicMean

private theorem actual_fixed_cap_waist_density_moving (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (gs ns : ℕ → ℕ)
    (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → ℝ) (hL : ∀ m, Ls m ∈ Icc 0 L0) :
    Tendsto (fun m => prelimitCapWaistDensity P (gs m) (ns m) (j + 2) (Ls m) -
      localCapWaistDensity P G lam j (Ls m)) atTop (𝓝 0) := by
  let k := j + 2
  let x := localX lam
  let U (m : ℕ) := ((ns m : ℝ) / physicalArea (gs m) (ns m) /
    (localP * primitiveSaddleX (gs m) (ns m))) *
    primitiveSaddleX (gs m) (ns m) ^ k *
    rootTerm P G (gs m) (ns m) 0 1 (fun _ => Ls m) k
  let U0 := lam / (areaDensity lam * localP * x) * x ^ k
  let B (m : ℕ) := boundaryProfile ((ns m : ℝ) / (gs m : ℝ)) (Ls m)
  let B0 (m : ℕ) := boundaryProfile lam (Ls m)
  let Y (m : ℕ) := WP.densityY ((ns m : ℝ) / (gs m : ℝ))
  let Y0 := WP.densityY lam
  let C (m : ℕ) := Ls m * capCoefficient P G (Ls m) j
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a, b, ha, hb, hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  have hx : 0 < x := by
    have hx := (WP.Analysis.physicalDensitySaddle_spec (lam / 2) (by positivity)).1.1
    rwa [show 2 * (lam / 2) = lam by ring] at hx
  have hparent : Tendsto (fun m => primitiveSaddleX (gs m) (ns m)) atTop (𝓝 x) :=
    actual_parent_tendsto_fixed_density gs ns hg lam hlam hd
  have hRoot := root_term_tendsto_one P G gs ns hg hn a b ha hb hcompact
    0 1 (Or.inl rfl) L0 hL0 (fun m _ => Ls m) (fun m _ => hL m) k
  have hCoeff :
      Tendsto (fun m => (ns m : ℝ) / physicalArea (gs m) (ns m) /
        (localP * primitiveSaddleX (gs m) (ns m))) atTop
        (𝓝 (lam / (areaDensity lam * localP * x))) := by
    have hc := coefficient_tendsto_finite_density gs ns hs lam hlam.le hg hd
    change Tendsto (fun m => (ns m : ℝ) / physicalArea (gs m) (ns m)) atTop
      (𝓝 (lam / areaDensity lam)) at hc
    have hv : Tendsto (fun m => (ns m : ℝ) / physicalArea (gs m) (ns m) /
        (localP * primitiveSaddleX (gs m) (ns m))) atTop
        (𝓝 (lam / areaDensity lam / (localP * x))) :=
      hc.div (hparent.const_mul localP)
        (mul_ne_zero (by unfold localP; positivity) hx.ne')
    rwa [show lam / areaDensity lam / (localP * x) =
      lam / (areaDensity lam * localP * x) by rw [div_div, mul_assoc]] at hv
  have hU : Tendsto U atTop (𝓝 U0) := by
    have hu := (hCoeff.mul (hparent.pow k)).mul hRoot
    simpa only [U, U0, localX, mul_one] using hu
  have hY (m : ℕ) : Y m ∈ Icc (0 : ℝ) WP.y₀ :=
    ⟨(WP.Analysis.densityY_spec _ (by positivity)).1.1,
      (WP.Analysis.densityY_spec _ (by positivity)).1.2.le⟩
  have hY0 : Y0 ∈ Icc (0 : ℝ) WP.y₀ :=
    ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1,(WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
  have hB : Tendsto (fun m => B m - B0 m) atTop (𝓝 0) := by
    simpa only [B, B0, Y, Y0, boundaryProfile, Fin.prod_univ_one] using moving_boundary_product_difference 1 L0
      (fun m _ => Ls m) (fun m _ => hL m) Y Y0 hY hY0
      (actual_densityY_tendsto_fixed_density gs ns lam hlam hd)
  have hBbound (m : ℕ) : |B m| ≤ Real.exp (L0 / 2) := by
    have hp := actual_boundary_factor_upper (Y m) (Ls m) (hY m) (hL m).1
    change |WP.boundaryFactor (Y m) (Ls m)| ≤ _
    rw [abs_of_nonneg hp.1]
    exact hp.2.trans (Real.exp_le_exp.mpr (by linarith [(hL m).2]))
  have hCbound (m : ℕ) : |C m| ≤ L0 * (Real.exp (L0 / 2) * primitivePlanarWeight P k) := by
    have hCap := cap_coefficient_nonneg P G (Ls m) j
    change |Ls m * capCoefficient P G (Ls m) j| ≤ _
    rw [abs_of_nonneg (mul_nonneg (hL m).1 hCap)]
    apply mul_le_mul (hL m).2 _ hCap hL0
    apply (cap_coefficient_upper P G (Ls m) (hL m).1 j).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(hL m).2]))
      (primitive_planar_weight_nonneg P j)
  have ht₁ := bdd_le_mul_tendsto_zero' (Real.exp (L0 / 2))
    (Eventually.of_forall hBbound) (by simpa only [sub_self] using hU.sub_const U0)
  have ht₂ := hB.mul_const U0
  have ht : Tendsto (fun m => B m * (U m - U0) + (B m - B0 m) * U0) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using ht₁.add ht₂
  have h := bdd_le_mul_tendsto_zero' _ (Eventually.of_forall hCbound) ht
  apply h.congr'
  filter_upwards [hg.eventually_ge_atTop 2, hn.eventually_ge_atTop k] with m hgm hnm
  rw [actual_fixed_cap_waist_density_factor P G _ _ k hgm (by dsimp only [k]; omega)
      hnm _ (hL m).1,
    WP.V5.Stage1.CapFunctional.first_boundary_cap_coefficient P G (Ls m) (hL m).1 j]
  unfold U U0 B B0 C localCapWaistDensity
  ring

/-- Exact term-by-term compact-uniform physical waist density limit of
(X.2). This supplies the original scalar limit for every fixed k≥2. -/
theorem actual_fixed_cap_waist_density_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (gs ns : ℕ → ℕ)
    (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ L ∈ Icc 0 L0,
      |prelimitCapWaistDensity P (gs m) (ns m) (j + 2) L -
        localCapWaistDensity P G lam j L| < ε := by
  let f (m : ℕ) (L : ℝ) := prelimitCapWaistDensity P (gs m) (ns m) (j + 2) L -
    localCapWaistDensity P G lam j L
  let Ls (m : ℕ) := if hm : ∃ L ∈ Icc 0 L0, ε ≤ |f m L| then Classical.choose hm else 0
  have hL (m : ℕ) : Ls m ∈ Icc 0 L0 := by
    unfold Ls
    split_ifs with hm
    · exact (Classical.choose_spec hm).1
    · exact ⟨le_rfl, hL0⟩
  have h := actual_fixed_cap_waist_density_moving P G gs ns hs hg lam hlam hd j L0 hL0 Ls hL
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with m hm L hL'
  have hsmall : |f m (Ls m)| < ε := by simpa only [Real.dist_eq, sub_zero] using hm
  by_contra! hlarge
  have hbad : ∃ L ∈ Icc 0 L0, ε ≤ |f m L| := ⟨L, hL', hlarge⟩
  unfold Ls at hsmall
  rw [dite_eq_left hbad] at hsmall
  exact ((Classical.choose_spec hbad).2.not_gt hsmall)

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
