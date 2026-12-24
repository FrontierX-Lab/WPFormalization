import Papers.WP.Proof.Local.FlowStableGap

/-! From vanishing conditional defects to a.e. invariance under every fixed shear. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

attribute [local instance] stableHaar stableRight

/-- Invariance in the lifted Haar measure, for a fixed right translation. -/
def FrameFixed (Γ : SurfaceGroup) (S : Set (FrameBundle Γ)) (g : PSL2) : Prop :=
  ∀ᵐ x ∂modelFrameHaar, frameProjection Γ (x * g) ∈ S ↔ frameProjection Γ x ∈ S

variable {Γ : SurfaceGroup} {a : ℝ} {u : ℝ → PSL2} {S : Set (FrameBundle Γ)}

theorem FrameFixed.mul {g k : PSL2} (hg : FrameFixed Γ S g) (hk : FrameFixed Γ S k) :
    FrameFixed Γ S (g * k) := by
  have h := (eventually_mul_right_iff modelFrameHaar g).mpr hk
  filter_upwards [hg, h] with x hx hy
  rw [← mul_assoc]
  exact hy.trans hx

theorem VisitsFrames.fixed_shear (h : VisitsFrames Γ a)
    (hu : Continuous u) (hu' : ∀ s t, u (s + t) = u s * u t)
    (hscale : ∀ (n : ℕ) (t : ℝ),
      u (t * Real.exp (-(n : ℝ))) * motion (n * a) = motion (n * a) * u t)
    (hS : MeasurableSet S) (hg : ∀ t, FrameFixed Γ S (motion t)) (r : ℝ) :
    FrameFixed Γ S (u r) := by
  have hc : ∀ t, FrameFixed Γ Sᶜ (motion t) :=
    fun t => (hg t).mono (fun _ hx => not_congr hx)
  have hf : ∀ᵐ x ∂modelFrameHaar, ∀ᵐ t : ℝ ∂volume,
      frameProjection Γ (x * u t) ∈ S ↔ frameProjection Γ x ∈ S := by
    have hr := frameRecurs Γ a
    filter_upwards [h, hr.ae_mem hu hu' hscale hS hg, hr.ae_mem hu hu' hscale hS.compl hc]
      with x hret hx hy
    by_cases hmem : frameProjection Γ x ∈ S
    · exact (hx hret hmem).mono fun _ h' => iff_of_true h' hmem
    exact (hy hret hmem).mono fun _ h' => iff_of_false h' hmem
  filter_upwards [hf, (eventually_mul_right_iff modelFrameHaar (u r)).mpr hf] with x hx hy
  obtain ⟨t, ht, ht'⟩ := (hy.and ((eventually_add_left_iff volume r).mpr hx)).exists
  rw [hu', ← mul_assoc] at ht'
  exact ht.symm.trans ht'

theorem VisitsFrames.fixed_up (h : VisitsFrames Γ 1)
    (hS : MeasurableSet S) (hg : ∀ t, FrameFixed Γ S (motion t)) (r : ℝ) :
    FrameFixed Γ S (up r) := by
  refine h.reverse.fixed_shear continuous_up up_add ?_ hS hg r
  intro n t
  rw [up_motion, mul_neg, mul_one, neg_neg, mul_assoc, Real.exp_neg, inv_mul_cancel₀
    (Real.exp_ne_zero _), mul_one]

theorem VisitsFrames.fixed_dn (h : VisitsFrames Γ 1)
    (hS : MeasurableSet S) (hg : ∀ t, FrameFixed Γ S (motion t)) (r : ℝ) :
    FrameFixed Γ S (dn r) := by
  refine h.fixed_shear continuous_dn dn_add ?_ hS hg r
  intro n t
  rw [dn_motion, mul_one, mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _),
    mul_one]

end WP.V5.Local.ConformalWitness.Hopf
