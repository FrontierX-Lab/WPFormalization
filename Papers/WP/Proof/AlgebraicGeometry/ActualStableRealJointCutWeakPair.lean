import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakTransverse

/-! Exact volume comparison after removing the distinguished and transverse cutoffs. -/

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

theorem mass_pair (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hex : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (D : I → Set E) (hs : ∀ i, D i ⊆ M i)
    {r : ℝ} (hr : 0 < r) (μ : I → E → ℝ)
    (ho : ∀ i, IsOpen (M i)) (hf : ∀ k, ∀ᵐ y, U.weight k y ≠ 0 → y ∈ M (U.chart k))
    (hμ : ∀ i, ∀ x ∈ D i, ContDiffAt ℝ 1 (μ i) x)
    (hR : ∀ i, ∀ x ∈ M i, x ∉ D i → ∀ᶠ y in 𝓝 x, r ≤ μ i y)
    (hd : ∀ i, IsOpen (D i))
    (hd' : ∀ e x, x ∈ C.overlap e → (x ∈ D (C.source e) ↔ C.arrow e x ∈ D (C.target e)))
    (hm : ∀ k, Measurable (μ (U.chart k))) (hp : ∀ i, ∀ x ∈ M i, 0 < μ i x)
    (hI : ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) →
      μ (C.source e) x = μ (C.target e) (C.arrow e x))
    (θ : I → E → Alt d 1) (T : I → E → Alt d 2)
    (ht : ∀ i, ∀ x ∈ D i, Differentials (θ i) (T i) x)
    (hθ : CompatibleOn C D θ) (hT : CompatibleOn C D T)
    (p : ℝ → ℝ) (hcont : Continuous p) (h₀ : p 0 = 0)
    (hτ : ∀ i, ∀ x ∈ D i, ∃ τ, θ i x ![τ] = 1 ∧ η i x ![τ] = p (μ i x) ∧
      (∀ v, Q i x ![τ, v] = -fderiv ℝ (μ i) x v) ∧ (∀ v, (Q i x + A i x) ![τ, v] = 0) ∧
      (∀ v, T i x ![τ, v] = 0))
    (χ : ℕ → I → E → ℝ) (hc : Transverse C M D Q A T η θ μ χ)
    (hi : ∀ k, Integrable (fun x => U.weight k x * liouville (Q (U.chart k) x)))
    (hj : ∀ k, Integrable (fun x =>
      U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x))) :
    (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)) =
       ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x) := by
  let F := fun k => difference (Q (U.chart k)) (A (U.chart k)) (U.weight k)
  have hF (k) : F k = (fun x => U.weight k x *
      liouville (Q (U.chart k) x + A (U.chart k) x)) -
        (fun x => U.weight k x * liouville (Q (U.chart k) x)) := by
    funext y
    unfold F difference
    rw [Pi.sub_apply, mul_sub]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  suffices h : (∑ k, ∫ y, F k y) = 0 by
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro k _
    rw [hF, ← integral_sub (hj k) (hi k)]
    rfl
  refine remove_others (fun k => μ (U.chart k)) F (fun k => M (U.chart k))
    (fun j k => χ j (U.chart k)) hm (fun k => ho _) (fun k => ?_) (fun k => ?_)
    (fun k => hp _) (fun j k => hc.regular j _) (fun k => hc.limit _) (fun j => ?_)
  · rw [hF]
    exact (hj k).sub (hi k)
  · filter_upwards [hf k] with x hx hx' using hx (left_ne_zero_of_mul hx')
  have hB : CompatibleOn C D (Q + A) := by
    intro e x hx hx'
    simp only [Pi.add_apply, hQ e x hx (hs _ hx'), hA e x hx (hs _ hx')]
    rfl
  refine ⟨fun k => stripWeight (D (U.chart k)) (μ (U.chart k)) (χ j (U.chart k))
    (U.weight k) (Q (U.chart k)) ((Q + A) (U.chart k)) (η (U.chart k)), ?_, ?_⟩
  · refine inner_flux C U hex D hd' Q θ (Q + A) T η p μ (χ j) hd hτ
      (fun i x hx => hq i x (hs _ hx)) ?_ ht
      (fun e x hx h => hQ e x hx (hs _ h)) hθ hB hT hμ
      (fun i x hx => (hc.regular j i x (hs _ hx)).1)
      (hc.inner_flux j) (hc.strip hs hR j)
      (fun e x hx h => ⟨hc.invariant j e x hx (hs _ h), hI e x hx (hs _ h)⟩)
      hr hm hcont h₀
    intro i x hx
    simpa only [Pi.add_apply, add_zero] using
      (hq i x (hs _ hx)).add (ha i x (hs _ hx)).closed
  exact rim_test C U hex M he Q η A hq ha hQ hη hA D hr μ (χ j) ho hf hμ hR
    (fun i x hx => (hc.regular j i x hx).1) (hc.outer_flux j) (hc.support j)
    (fun e x hx h => ⟨hc.invariant j e x hx h, hI e x hx h⟩)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
