import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiPatchDensity

/-! Local equations for finitely many disjoint puncture motions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {t : X → ℂ} {G φ : ℂ → ℂ} {H : X → ℂ → ℂ}

variable {ψ : ℂ → ℂ} {u : X → ℂ}

variable {ι : Type} [Fintype ι] {Φ : ι → ℂ → ℂ} {τ : ι → X → ℂ}

def finitePatches (Φ : ι → ℂ → ℂ) (a : ι → ℂ) (w : ℂ) := ∑ i, a i * Φ i w

theorem finite_smooth (h : ∀ i, ContDiff ℝ 1 (Φ i)) (a : ι → ℂ) :
    ContDiff ℝ 1 (finitePatches Φ a) :=
  ContDiff.sum (f := fun i z => a i * Φ i z) fun i _ => contDiff_const.mul (h i)

theorem finite_off {w : ℂ} (hz : ∀ i, Φ i =ᶠ[𝓝 w] 0) (a : ι → ℂ) :
    finitePatches Φ a =ᶠ[𝓝 w] 0 := by
  filter_upwards [eventually_all.mpr hz] with z h
  simp [finitePatches, h]

theorem finite_single {w : ℂ} (i : ι)
    (hz : ∀ j, j ≠ i → Φ j =ᶠ[𝓝 w] 0) (a : ι → ℂ) :
    finitePatches Φ a =ᶠ[𝓝 w] fun z => a i * Φ i z := by
  have he : ∀ᶠ z in 𝓝 w, ∀ j : ι, j ≠ i → Φ j z = 0 :=
    eventually_all.mpr fun j => by
      by_cases h : j = i
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      exact (hz j h).mono fun _ hm _ => hm
  filter_upwards [he] with z h
  exact Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, mul_zero]) (by simp)

theorem finite_equation {z : ℂ} {a m : ι → ℂ} (hg : ContinuousAt G z)
    (hs : ∃ i, ∀ j, j ≠ i → Φ j =ᶠ[𝓝 (G z)] 0)
    (h : ∀ i, dbar (shift G (Φ i) (a i)) z = m i * dz (shift G (Φ i) (a i)) z ∧
      (Φ i =ᶠ[𝓝 (G z)] 0 → m i = 0)) :
    dbar (shift G (finitePatches Φ a) 1) z =
      (∑ i, m i) * dz (shift G (finitePatches Φ a) 1) z := by
  obtain ⟨i, hs⟩ := hs
  have he : shift G (finitePatches Φ a) 1 =ᶠ[𝓝 z] shift G (Φ i) (a i) := by
    filter_upwards [hg.eventually (finite_single i hs a)] with w hw
    simp [shift, hw]
  have hm : (∑ j, m j) = m i :=
    Finset.sum_eq_single i (fun j _ hj => (h j).2 (hs j hj)) (by simp)
  simpa only [dbar, dz, he.fderiv_eq, hm] using (h i).1

omit [Fintype ι] in
theorem sum_analytic {μ : ι → X → Coeff} (h : ∀ i, AnalyticAt ℝ (μ i) x)
    (s : Finset ι) : AnalyticAt ℝ (fun y => ∑ i ∈ s, μ i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (analyticAt_const (v := (0 : Coeff)) (x := x) (𝕜 := ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end WP.Analysis.PlanarRegularity.Beltrami
