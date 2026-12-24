import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakAmount
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakKernelLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakShield

/-! The frozen level integral is independent of how the outer collar is tapered. -/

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
def sectionMass {C : OpenSmoothChartArrows I J E} (U : TracePartition C N)
    (D : I → Set E) (μ χ : I → E → ℝ)
    (Q B T : I → E → Alt d 2) (θ : I → E → Alt d 1) :=
  fun k => stripWeight (D (U.chart k)) (μ (U.chart k)) (χ (U.chart k))
    (U.weight k) (frozen (Q (U.chart k)) (T (U.chart k)) (θ (U.chart k))
      (μ (U.chart k)) 0) (B (U.chart k)) (θ (U.chart k))

set_option maxHeartbeats 820000 in
-- Specialize both signed cutoff limits with the same chartwise fields and partition.
theorem mass_section_limit (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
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
    (p : ℝ → ℝ) (hcont : Continuous p)
    (hτ : ∀ i, ∀ x ∈ D i, ∃ᶠ y in 𝓝 x, Direction (Q i y) (Q i y + A i y)
      (T i y) (θ i y) (η i y) (fderiv ℝ (μ i) y) (p (μ i y)))
    (χ : ℕ → I → E → ℝ) (hc : DenseShield C M D Q A T η θ μ χ)
    (hi : ∀ k, Integrable (fun x => U.weight k x * liouville (Q (U.chart k) x)))
    (hj : ∀ k, Integrable (fun x =>
      U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x))) :
    Tendsto (fun j => p 0 * stripMass r (fun k => μ (U.chart k))
      (sectionMass U D μ (χ j) Q (Q + A) T θ)) atTop
      (𝓝 ((∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x)) -
        ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x))) := by
  let F := fun k => difference (Q (U.chart k)) (A (U.chart k)) (U.weight k)
  have hF (k) : F k = (fun x => U.weight k x *
      liouville (Q (U.chart k) x + A (U.chart k) x)) -
        (fun x => U.weight k x * liouville (Q (U.chart k) x)) := by
    funext y
    unfold F difference
    rw [Pi.sub_apply, mul_sub]
  have heq : (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x)) -
      (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)) =
      -(∑ k, ∫ y, F k y) := by
    rw [← neg_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hF, ← integral_sub (hj k) (hi k)]
    rfl
  rw [heq]
  refine rim_amount_limit (fun k => μ (U.chart k)) F (fun k => M (U.chart k))
    (fun j k => χ j (U.chart k)) hm (fun k => ho _) (fun k => ?_) (fun k => ?_)
    (fun k => hp _) (fun j k => hc.regular j _) (fun k => hc.limit _) _ (fun j => ?_)
  · rw [hF]
    exact (hj k).sub (hi k)
  · filter_upwards [hf k] with x hx hx' using hx (left_ne_zero_of_mul hx')
  have hB : CompatibleOn C D (Q + A) := by
    intro e x hx hx'
    simp only [Pi.add_apply, hQ e x hx (hs _ hx'), hA e x hx (hs _ hx')]
    rfl
  have hb (i) (x) (hx : x ∈ D i) : Differentials ((Q + A) i) 0 x := by
    simpa only [Pi.add_apply, add_zero] using
      (hq i x (hs _ hx)).add (ha i x (hs _ hx)).closed
  have hk (t i) (x) (hx : x ∈ D i) : ∃ τ, τ ≠ 0 ∧
      Kernel (frozen (Q i) (T i) (θ i) (μ i) t x) ((Q + A) i x) (T i x) τ := by
    refine null_limit (level_closed (hq _ _ (hs _ hx)) (ht _ _ hx) (hμ _ _ hx) t).1
      (hb _ _ hx).1 (ht _ _ hx).2.1 ((hτ i x hx).mono ?_)
    rintro y ⟨τ, h₁, _, h₂, h₃, h₄⟩
    have hn : τ ≠ 0 := fun ht' =>
      zero_ne_one (((θ i y).toAlternatingMap.map_coord_zero 0 ht').symm.trans h₁)
    exact ⟨τ, hn, level_horizontal _ _ _ _ _ _ h₁ h₂ h₄, h₃, h₄⟩
  refine ⟨fun k => stripWeight (D (U.chart k)) (μ (U.chart k)) (χ j (U.chart k))
    (U.weight k) (Q (U.chart k)) ((Q + A) (U.chart k)) (η (U.chart k)), ?_, ?_⟩
  · have hk' := kernel_inner_limit C U hex D hd' Q θ (Q + A) T η p μ (χ j) hd hk
      (fun i x hx => dense_contraction (hq i x (hs _ hx)) (hb _ _ hx) (ht i x hx)
        (ha i x (hs _ hx)) (hμ i x hx) hcont (hτ i x hx))
      (fun i x hx => hq i x (hs _ hx)) hb ht
      (fun e x hx h => hQ e x hx (hs _ h)) hθ hB hT hμ
      (fun i x hx => (hc.regular j i x (hs _ hx)).1)
      (fun t i x hx => hc.inner_flux j t i x hx (hs _ hx)
        (hq _ _ (hs _ hx)) (ha _ _ (hs _ hx)) (ht _ _ hx) (hμ _ _ hx))
      (hc.strip hs hR j)
      (fun e x hx h => ⟨hc.invariant j e x hx (hs _ h), hI e x hx (hs _ h)⟩)
      hr hm hcont
    exact ⟨hk'.1,hk'.2.1⟩
  exact rim_test C U hex M he Q η A hq ha hQ hη hA D hr μ (χ j) ho hf hμ hR
    (fun i x hx => (hc.regular j i x hx).1) (fun i x hx => hc.outer_flux j i x hx (hq _ _ hx)
      (ha _ _ hx)) (hc.support j)
    (fun e x hx h => ⟨hc.invariant j e x hx h, hI e x hx h⟩)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
