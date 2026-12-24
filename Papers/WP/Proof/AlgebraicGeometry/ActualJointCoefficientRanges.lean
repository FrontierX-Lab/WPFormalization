import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientComponents
import Papers.WP.Proof.Statements.Coefficients
import Papers.WP.Proof.Coefficients.DegreeProfileRegularity
import Papers.WP.Proof.Statements.V5.Foundations.HarmonicStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr3.JointCutoffPoleStatements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual

/-! Uniform coefficient windows and the extraction estimate with a common Poisson cutoff. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_coefficient_model_subexponential :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      ∀ k : ℕ, k≤3*g-2 →
        Real.exp (-C*(Real.log ((g : ℝ)+1))^2) ≤
          bracketB jointTheory g k/oneBoundaryBracketModel g k ∧
        bracketB jointTheory g k/oneBoundaryBracketModel g k ≤ Real.exp (C*Real.sqrt g) :=
  coefficient_model_subexponential jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_coefficient_model_logarithmic :
    ∀ ε : ℝ, 0<ε → ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      ∀ k : ℕ, k≤3*g-2 →
        |Real.log (bracketB jointTheory g k/oneBoundaryBracketModel g k)|/(g : ℝ) ≤ ε :=
  coefficient_model_logarithmic jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_linear_mesh_profile_limit :
    ∀ (α : ℝ) (_hα : α ∈ Ioo 0 3),
    Tendsto (fun g : ℕ => linearMeshProfile jointTheory g α) atTop (𝓝 (logDegreeProfile α)) :=
  linear_mesh_profile_limit jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_interior_mixed_ratio_limit :
    ∀ (ks : ℕ → ℕ) (α : ℝ)
    (_hα : α ∈ Ioo 0 3) (_hk : ∀ᶠ g in atTop, ks g < 3 * g - 2)
    (_hlim : Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 α)),
    Tendsto (fun g : ℕ => mixedJ jointTheory g (ks g) / ((g : ℝ)^2*mixedJ jointTheory g (ks g+1)))
      atTop (𝓝 (2*α*(3-α)/saddleZeta ((3-α)/2))) :=
  interior_mixed_ratio_limit jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_interior_boundary_ratio_limit :
    ∀ (ks : ℕ → ℕ) (α : ℝ)
    (_hα : α ∈ Ioo 0 3) (_hk : ∀ᶠ g in atTop, ks g < 3 * g - 2)
    (_hlim : Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 α)),
    Tendsto (fun g : ℕ => boundaryA jointTheory g (ks g)/boundaryA jointTheory g (ks g+1))
      atTop (𝓝 (2*Real.pi^2/saddleZeta ((3-α)/2))) :=
  interior_boundary_ratio_limit jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_top_positive_codimension_limits :
    ∀ (ms : ℕ → ℕ)
    (_hm : ∀ᶠ g in atTop, 1 ≤ ms g ∧ ms g ≤ 3 * g - 2)
    (_hlim : Tendsto (fun g : ℕ => (ms g : ℝ)/g) atTop (𝓝 0)),
    Tendsto (fun g : ℕ => mixedJ jointTheory g (3*g-2-ms g) /
      ((g : ℝ)^2*mixedJ jointTheory g (3*g-2-ms g+1))) atTop (𝓝 (12/5)) ∧
    Tendsto (fun g : ℕ =>
      (boundaryA jointTheory g (3*g-2-ms g)/boundaryA jointTheory g (3*g-2-ms g+1)) /
        (4*Real.pi^2*(g : ℝ)/(5*ms g))) atTop (𝓝 1) :=
  top_positive_codimension_limits jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

open WP.V5.CoefficientsVolume

set_option maxHeartbeats 4000000 in
-- Clearing both weight denominators requires the bound used by GapBlock.lean.
theorem joint_bottom_ratio_gap_block :
    ∀ (g k : ℕ) (_hg : 1 ≤ g)
    (_hk : k < 3 * g - 2) (η : ℝ) (_hη : 0 < η)
    (_hgap : 1 + η ≤ bracketAdjacentRatio jointTheory g k),
    let δ : ℝ := η/(2*(2+η))
    ∀ j : ℕ, k≤j → j<3*g-2 → (j : ℝ)≤(1+δ)*k →
      oneBoundaryRatioWeight g j / oneBoundaryRatioWeight g k ≤ (2*(j:ℝ)+3)/(2*(k:ℝ)+3) ∧
      (2*(j:ℝ)+3)/(2*(k:ℝ)+3) ≤ 1+δ ∧
      1+η/2 ≤ bracketAdjacentRatio jointTheory g k * oneBoundaryRatioWeight g k /
        oneBoundaryRatioWeight g j ∧
      bracketAdjacentRatio jointTheory g k * oneBoundaryRatioWeight g k /
        oneBoundaryRatioWeight g j ≤ bracketAdjacentRatio jointTheory g j := by
  intro g k hg hk η hη hgap
  dsimp only
  let δ : ℝ := η/(2*(2+η))
  have hδ : 0≤δ := by dsimp [δ];positivity
  intro j hkj hj hstep
  have hw := oneBoundaryRatioWeight_pos g k hk
  have hwj := oneBoundaryRatioWeight_pos g j hj
  have hfactor : 2*(j:ℝ)+3≤(1+δ)*(2*(k:ℝ)+3) := by
    nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α:=ℝ) k)]
  have hmk : ((3*g-2-j:ℕ):ℝ)≤((3*g-2-k:ℕ):ℝ) := by
    exact_mod_cast (show 3*g-2-j≤3*g-2-k by omega)
  have hweight : oneBoundaryRatioWeight g j≤(1+δ)*oneBoundaryRatioWeight g k := by
    unfold oneBoundaryRatioWeight
    calc
      _≤(2*(j:ℝ)+3)*((3*g-2-k:ℕ):ℝ) := mul_le_mul_of_nonneg_left hmk (by positivity)
      _≤((1+δ)*(2*(k:ℝ)+3))*((3*g-2-k:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
      _=_ := by ring
  have hmono : bracketAdjacentRatio jointTheory g k*oneBoundaryRatioWeight g k≤
      bracketAdjacentRatio jointTheory g j*oneBoundaryRatioWeight g j := by
    have H := (mixedJ_ratio_monotone jointTheory g hg) hk hj hkj
    rw [bracketAdjacentRatio_eq_mixedJ jointTheory g k hg hk,bracketAdjacentRatio_eq_mixedJ
      jointTheory g j hg hj]
    have hek : Real.pi^2*(mixedJ jointTheory g k/mixedJ jointTheory g
      (k+1))/(2*oneBoundaryRatioWeight g k)*
        oneBoundaryRatioWeight g k=(Real.pi^2/2)*(mixedJ jointTheory g k/mixedJ jointTheory g
          (k+1)) := by
      field_simp
    have hej : Real.pi^2*(mixedJ jointTheory g j/mixedJ jointTheory g
      (j+1))/(2*oneBoundaryRatioWeight g j)*
        oneBoundaryRatioWeight g j=(Real.pi^2/2)*(mixedJ jointTheory g j/mixedJ jointTheory g
          (j+1)) := by
      field_simp
    rw [hek,hej]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  refine ⟨?_, (div_le_iff₀ (by positivity)).mpr hfactor, ?_, (div_le_iff₀ hwj).mpr hmono⟩
  · rw [div_le_div_iff₀ hw (by positivity)]
    unfold oneBoundaryRatioWeight
    calc
      _ = (2*(j:ℝ)+3)*(2*(k:ℝ)+3)*((3*g-2-j:ℕ):ℝ) := by ring
      _ ≤ (2*(j:ℝ)+3)*(2*(k:ℝ)+3)*((3*g-2-k:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left hmk (by positivity)
      _ = _ := by ring
  · have hηden : 2*(2+η) ≠ 0 := by positivity
    have he : (1+η/2)*(1+δ) = 1+3*η/4 := by dsimp [δ];field_simp;ring
    apply (le_div_iff₀ hwj).mpr
    calc
      _ ≤ (1+η/2)*((1+δ)*oneBoundaryRatioWeight g k) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = (1+3*η/4)*oneBoundaryRatioWeight g k := by rw [← mul_assoc, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hgap, hη]) hw.le

end WP.Task2.CoefficientsWindows

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

theorem joint_small_and_intermediate_bottom_rates :
    ∃ δ₀ C : ℝ, 0<δ₀ ∧ δ₀<1 ∧ 0<C ∧ ∃ G : ℕ,
      ∀ g : ℕ, G≤g → 1≤g →
        (∀ k : ℕ, k<3*g-2 → (k : ℝ)≤δ₀*Real.sqrt g →
          0≤bracketAdjacentRatio jointTheory g k-1 ∧
          bracketAdjacentRatio jointTheory g k-1≤C*((k : ℝ)+1)/g) ∧
        (∀ k : ℕ, k<3*g-2 → δ₀*Real.sqrt g≤k →
          (k : ℝ)≤(g : ℝ)^(3/4 : ℝ) →
          0≤bracketAdjacentRatio jointTheory g k-1 ∧
          bracketAdjacentRatio jointTheory g k-1≤C*(Real.log ((g : ℝ)+1)/Real.sqrt k+
            Real.sqrt ((k : ℝ)/g)+1/(k : ℝ))) :=
  small_and_intermediate_bottom_rates jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.V5.Task2.HigherOrder.Repr3

open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology BigOperators
open WP WP.HigherOrder
open WP.V5.Task2.HigherOrder.Repr2

theorem joint_poisson_poles_with_joint_local_cutoff :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Kc : ℕ, ∃ C₀ C H : ℝ,
      0 < C₀ ∧ 0 < C ∧ 1 < H ∧
      (∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          C₀*Real.log (complexity g p:ℝ) ≤ min (complexity g p:ℝ) (k:ℝ) →
          let h : ℝ := complexity g p
          let T := Real.sqrt (A₀*Real.log h)
          T^2 = A₀*Real.log h ∧
          ∃ F : ℂ → ℂ, IsLocalFiniteMarkedModel jointTheory g p k Kc x (16*T) F ∧
            ‖((Real.sqrt (h*euler Psi x)*cuspMass jointTheory g p k x:ℝ):ℂ)-
              (2*Real.pi:ℂ)⁻¹*(∫ t : ℝ in Icc (-T) T, F (Complex.I*(t:ℂ)))‖ ≤ C/h^2) ∧
      (∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          let h : ℝ := complexity g p
          let M := min h (k:ℝ)
          let T := Real.sqrt (A₀*Real.log h)
          T^2 = A₀*Real.log h ∧
          ∃ J : ℂ → ℂ, IsLocalFiniteMarkedModel jointTheory g p k 0 x (16*T) J ∧
            ‖(∫ t : ℝ in (-T)..T, J ((t:ℂ)*Complex.I))/(2*Real.pi:ℂ)-
              (((1/Real.sqrt (2*Real.pi))*
                (1+∑ j ∈ Finset.Icc 1 3,
                  WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j):ℝ):ℂ)‖ ≤
                C*(1/M^4+1/h^2)) ∧
      (∀ j : ℕ, 1 ≤ j →
        (fun x : ℝ => WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x-
          PowerSeries.coeff j poissonStirlingSeries*Real.rpow (Psi x) (-(j:ℝ)))
          =O[𝓝[>] (0:ℝ)] (fun x => Real.rpow (Psi x) (1-(j:ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ Cj η : ℝ, 0 < Cj ∧ 0 < η ∧ η < xCritical ∧
        ∀ x ∈ Ioo (xCritical-η) xCritical,
          |WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x| ≤ Cj ∧
          |uncorrectedPoissonQuotient p j x| ≤ Cj) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∃ Cj : ℝ, 0 < Cj ∧
        (∀ x ∈ Ioo (0:ℝ) xCritical,
          |uncorrectedPoissonQuotient p j x| ≤ Cj*(1+Real.rpow (Psi x) (1-(j:ℝ)))) ∧
        (∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
          1 ≤ (complexity g p:ℝ)*Psi x →
            |uncorrectedPoissonQuotient p j x/(complexity g p:ℝ)^j| ≤
              Cj/(complexity g p:ℝ))) ∧
      (∀ g k : ℕ, Stable g p →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
          1/(min (complexity g p:ℝ) (k:ℝ))^4 ≤ 1/(complexity g p:ℝ)) :=
  poisson_poles_with_joint_local_cutoff jointTheory

end WP.V5.Task2.HigherOrder.Repr3
