import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeProjectionComparison

/-! A directed step can be certified in any two equivalent contour clocks.
The hypothesis is expressed entirely with the limiting labels and graph
distances, without a reference to the quotient metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_certified_step (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ s t x y : I, ∀ h : ℝ, w.2 (s, x) ≤ 0 → w.2 (t, y) ≤ 0 →
      w.1.2 x - w.1.2 y = h → circleLabelCost 1 (head w.1.2) x y ≤ h →
      w.1.2 s - w.1.2 t = h ∧ dist (proj w s) (proj w t) ≤ h := by
  filter_upwards [ae_projection_zero hφ hμ, ae_label_le hφ hμ, ae_limit_comm hφ hμ] with w hz hl hc
  have he (s x : I) (h : w.2 (s, x) ≤ 0) : w.1.2 s = w.1.2 x := by
    have h' := hl x s
    rw [hc x s] at h'
    exact le_antisymm (sub_nonpos.mp ((hl s x).trans h)) (sub_nonpos.mp (h'.trans h))
  intro s t x y h hs ht hxy ha
  rw [he _ _ hs, he _ _ ht, (hz _ _).mp hs, (hz _ _).mp ht]
  refine ⟨hxy, ?_⟩
  have hd := codeProjection_dist_le (finiteTreeSame 1 (head w.1.1))
    (finiteCost 1 (head w.1.2)) (fun _ _ => ENNReal.ofReal_ne_top) x y
  rw [finiteCost, ENNReal.toReal_ofReal
    (circleLabelCost_nonneg 1 _ (head w.1.2).continuous x y)] at hd
  exact hd.trans ha

def Down (w : Boltzmann.Triple) (s t : I) (a : ℝ) : Prop :=
  ∃ x y : I, w.2 (s, x) ≤ 0 ∧ w.2 (t, y) ≤ 0 ∧
    w.1.2 x - w.1.2 y = a ∧ circleLabelCost 1 (head w.1.2) x y ≤ a

def Visits (ω : Observed) (j : ℕ) (bad : ℕ → Set Observed) : Prop :=
  0 < ω.1.2 ((0 : I), ω.2) → ∃ x a, Mesh ω.1 0 ω.2 (2 ^ j) x a ∧ ∀ i < 2 ^ j, ω ∉ bad i →
    Down ω.1 (x (i + 1)) (x i) a ∨ Down ω.1 (x (i + 1)) (x (i + 2)) a

theorem ae_projection_eq_of_visits (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {bad : ℕ → ℕ → Set Observed} {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hp : ∀ j : ℕ, ∀ i < 2 ^ j, (observedLaw μ).real (bad j i) ≤ K * c ^ j)
    (hm : ∀ᵐ ω : Observed ∂observedLaw μ, ∀ᶠ j in atTop, Visits ω j (bad j)) :
    ∀ᵐ ω : Observed ∂observedLaw μ,
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) = ω.1.2 ((0 : I), ω.2) := by
  apply ae_projection_eq_of_coverage hφ hμ hc hc' hp
  filter_upwards [hm, (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
    (ae_certified_step hφ hμ)] with ω h hs
  filter_upwards [h] with j hj
  intro hd
  obtain ⟨x, a, hx, ha⟩ := hj hd
  have ha' : 0 < a := lt_of_le_of_ne hx.2.2.1 (fun he => by
    rw [← hx.2.2.2.1, ← he, mul_zero] at hd
    exact lt_irrefl _ hd)
  refine ⟨x, a, hx, ?_⟩
  intro i hi hb
  rcases ha i hi hb with ⟨u, v, hu, hv, he, hcost⟩ | ⟨u, v, hu, hv, he, hcost⟩
  · obtain ⟨hz, hdist⟩ := hs _ _ u v _ hu hv he hcost
    rw [dist_comm] at hdist
    exact Or.inl ⟨sub_pos.mp (hz.symm ▸ ha'), hdist⟩
  · obtain ⟨hz, hdist⟩ := hs _ _ u v _ hu hv he hcost
    exact Or.inr ⟨sub_pos.mp (hz.symm ▸ ha'), hdist⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
