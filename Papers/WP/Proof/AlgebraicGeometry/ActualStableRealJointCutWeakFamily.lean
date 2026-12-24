import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakFrozen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakMoving

/-! Testing the closed angular form at any fixed value of the moment parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}

def frozen (Q T : E → Alt d 2) (θ : E → Alt d 1) (μ : E → ℝ) (t : ℝ) (x : E) :=
  levelForm (Q x) (T x) (θ x) (fderiv ℝ μ x) (μ x) t

theorem frozen_push (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hex : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (θ : I → E → Alt d 1) (A : I → E → Alt d 2)
    (T : I → E → Alt d 2)
    {r : ℝ} (μ χ : I → E → ℝ)
    (ho : ∀ i, IsOpen (M i))
    (hd : ∀ i, ∀ x ∈ M i, ∃ τ, θ i x ![τ] = 1 ∧
      (∀ v, Q i x ![τ, v] = -fderiv ℝ (μ i) x v) ∧ (∀ v, A i x ![τ, v] = 0) ∧
      (∀ v, T i x ![τ, v] = 0))
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (A i) 0 x)
    (ht : ∀ i, ∀ x ∈ M i, Differentials (θ i) (T i) x)
    (hQ : CompatibleOn C M Q) (hθ : CompatibleOn C M θ) (hA : CompatibleOn C M A)
    (hT : CompatibleOn C M T)
    (hμ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (μ i) x)
    (hχ : ∀ i, ∀ x ∈ M i, ContDiffAt ℝ 1 (χ i) x)
    (hc : ∀ t i, ∀ x ∈ M i, boundaryFlux (frozen (Q i) (T i) (θ i) (μ i) t x)
      (A i x) (θ i x) (fderiv ℝ (χ i) x) = 0)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ u v, 0 < u → v < r →
      ∀ᶠ y in 𝓝 x, y ∈ M i → μ i y ∈ Ioo u v → χ i y = 0)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      χ (C.source e) x = χ (C.target e) (C.arrow e x) ∧
      μ (C.source e) x = μ (C.target e) (C.arrow e x)) (t : ℝ) :
    NullDerivative r (fun k => μ (U.chart k))
      (fun k => stripWeight (M (U.chart k)) (μ (U.chart k)) (χ (U.chart k)) (U.weight k)
        (frozen (Q (U.chart k)) (T (U.chart k)) (θ (U.chart k)) (μ (U.chart k)) t)
          (A (U.chart k)) (θ (U.chart k))) := by
  let D := fun i => frozen (Q i) (T i) (θ i) (μ i) t
  refine horizontal_push C U hex M he D θ A T ho ?_ ?_ ha ht ?_ hθ hA μ χ hμ hχ
    (hc t) hz hI
  · intro i x hx
    obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := hd i x hx
    have hn : τ ≠ 0 := fun ht' =>
      zero_ne_one (((θ i x).toAlternatingMap.map_coord_zero 0 ht').symm.trans h₁)
    exact ⟨τ, hn, level_horizontal _ _ _ _ _ _ h₁ h₂ h₄, h₃, h₄⟩
  · exact fun i x hx => level_closed (hq _ _ hx) (ht _ _ hx) (hμ _ _ hx) t
  intro e x hx hm
  have hf : μ (C.source e) =ᶠ[𝓝 x] μ (C.target e) ∘ C.arrow e := by
    filter_upwards [(C.overlapOpen e).eventually_mem hx, (ho _).eventually_mem hm] with
      y hy hy' using (hI e y hy hy').2
  have hg := (hμ _ _ ((he e x hx).mp hm)).differentiableAt one_ne_zero
  have hj := ((C.smooth e).contDiffAt ((C.overlapOpen e).mem_nhds hx)).differentiableAt
    (by simp)
  unfold D frozen
  rw [hf.fderiv_eq, fderiv_comp x hg hj, (hI _ _ hx hm).2, hQ _ _ hx hm, hT _ _ hx hm,
    hθ _ _ hx hm, level_change]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
