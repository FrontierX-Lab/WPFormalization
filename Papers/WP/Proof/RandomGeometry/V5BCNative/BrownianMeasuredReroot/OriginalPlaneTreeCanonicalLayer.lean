import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeChordCost

/-! At each fixed relative distance from the endpoints, take the mesh size to zero.
The repointing enters only through its two marginal laws and the correspondence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_chord_bounds (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂observedLaw μ, ChordBounds p := by
  have hm : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae (ae_certified_step hφ hμ),
    hm.quasiMeasurePreserving.ae (ae_label_le hφ hμ),
    hm.quasiMeasurePreserving.ae (ae_triple_geometry hφ hμ),
    hm.quasiMeasurePreserving.ae (ae_projection_zero hφ hμ)] with p hd hl hg hz
  exact ⟨hd, hl, hg.2.1, hz⟩

private theorem scale_layer {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j)
    {a d : ℝ} (ha : 0 < a) (he : (((2 ^ j : ℕ) : ℝ) + 1) * a = d) :
    (2 : ℕ) ^ (j - k) + 2 ^ (j - k) ≤ 2 ^ j + 1 ∧
      ((2 ^ (j - k) : ℕ) : ℝ) * a ≤ d / 2 ^ k := by
  have he' : (2 : ℕ) ^ (j - k) * 2 ^ k = 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  constructor
  · have h : (2 : ℕ) ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) hk)
    rw [← mul_two]
    exact (Nat.mul_le_mul_left _ h).trans (he'.le.trans (Nat.le_succ _))
  · rw [le_div_iff₀ (by positivity), mul_right_comm, ← he]
    have hp : ((2 ^ (j - k) : ℕ) : ℝ) * 2 ^ k = ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast he'
    rw [hp]
    linarith

def Paired (w : Observation × Observation) : Prop :=
  MetricBounds w.1.1 ∧ MetricBounds w.2.1 ∧
    ∃ G, Correspondence w.1 w.2 G ∧ ∃ x, RayLift w.1 w.2 G x

def LayerBound (w : Observation × Observation) (A : ℝ) (k : ℕ) : Prop :=
  let p := w.1
  let d := depth w.2.1.1.2
  A⁻¹ ≤ d → d ≤ A → 0 < d → ∀ R : ℝ, 0 ≤ R →
    (∀ s t : I, p.1.2 (s, t) ≤ d / 2 ^ k → dist (proj p.1 s) (proj p.1 t) ≤ R) →
    dist (proj p.1 0) (proj p.1 p.2) ≤ d + 8 * R

variable {ν : ProbabilityMeasure (Observation × Observation)}

set_option maxHeartbeats 350000 in
-- The quotient projection and two marginal transports elaborate at once.
theorem ae_chord_layer (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (hf : MeasurePreserving Prod.fst ν.toMeasure (observedLaw μ))
    (hs : MeasurePreserving Prod.snd ν.toMeasure (observedLaw μ))
    (hp : ∀ᵐ w ∂ν.toMeasure, Paired w)
    {A : ℝ} {k : ℕ} (hk : 1 ≤ k) {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, canonicalMass (observedLaw μ) A k j ≤ K * (2 * c) ^ j) :
    ∀ᵐ w ∂ν.toMeasure, LayerBound w A k := by
  obtain ⟨b, ψ, hb, hm, he⟩ := ae_chord_budget (observedLaw μ) A k hc hc' h
  have hb' : 0 < b := by linarith
  have hfst : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
  filter_upwards [hp, hs.quasiMeasurePreserving.ae he,
    hf.quasiMeasurePreserving.ae (ae_chord_bounds hφ hμ),
    hf.quasiMeasurePreserving.ae
      (hfst.quasiMeasurePreserving.ae (ae_mesh_projection hφ hμ hb))] with w hw hcost hbds hmod
  obtain ⟨hp, hq, G, hG, x, hx⟩ := hw
  unfold LayerBound
  intro p d h₀ h₁ hd R hR hcap
  obtain ⟨C, hC, hmesh⟩ := hmod d
  have ht := (tendsto_const_nhds (x := d + 8 * R)).add (hcost.mul_const (4 * C))
  rw [zero_mul, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hm.tendsto_atTop.eventually hmesh,
    hm.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj hj'
  let n : ℕ := 2 ^ ψ j
  let a := d / ((n : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have hstep (s t : I) (hst : p.1.2 (s, t) ≤ a) :
      dist (proj p.1 s) (proj p.1 t) ≤ C * b ^ ψ j := by
    apply hj s t
    apply hst.trans
    unfold a n
    push_cast
    exact div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
  have heq : ((n : ℝ) + 1) * a = d := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hsize, hlead⟩ := scale_layer hk hj' ha heq
  refine (canonical_comparison hG hp hq hx hbds hsize h₀ h₁ ha
    (by rw [Nat.cast_add, Nat.cast_one]; exact heq) (by positivity) hR hstep
    (fun s t hst => hcap s t (hst.trans hlead))).trans ?_
  exact le_of_eq (by ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
