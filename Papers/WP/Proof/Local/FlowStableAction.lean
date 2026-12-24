import Papers.WP.Proof.Local.FlowStableShear

/-! Ergodicity of the physical geodesic flow from forward returns modulo the deck group. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

attribute [local instance] stableHaar stableRight

variable {Γ : SurfaceGroup} {S : Set (FrameBundle Γ)}

theorem frame_fixed_all (hu : ∀ t, FrameFixed Γ S (up t))
    (hd : ∀ t, FrameFixed Γ S (dn t)) (hg : ∀ t, FrameFixed Γ S (motion t))
    (g : PSL2) : FrameFixed Γ S g := by
  have ht : FrameFixed Γ S turn := by
    rw [turn_shears]
    exact ((hu 1).mul (hd (-1))).mul (hu 1)
  have hk (x : PSL2) (hx : x ∈ ({1, turn} : Set PSL2)) : FrameFixed Γ S x := by
    rcases hx with rfl | hx
    · simpa only [motion_zero] using hg 0
    rw [mem_singleton_iff] at hx
    exact hx.symm ▸ ht
  obtain ⟨l, hl, r, hr, s, _, v, _, t, _, rfl⟩ := pivot_decomposition g
  exact (((hk l hl).mul (hd s)).mul (hg t)).mul
    ((hu v).mul (hk r hr))

theorem frame_const_of_fixed (hS : MeasurableSet S) (h : ∀ g, FrameFixed Γ S g) :
    EventuallyEmptyOrUniv S (ae (frameMeasure Γ)) := by
  let F := frameProjection Γ ⁻¹' S
  have hF : MeasurableSet F := hS.preimage (continuous_frameProjection Γ).measurable
  have hm : MeasurableSet {p : PSL2 × PSL2 | p.1 * p.2 ∈ F ↔ p.1 ∈ F} := by
    simp only [iff_iff_implies_and_implies, imp_iff_not_or]
    exact ((hF.compl.preimage measurable_mul).union (hF.preimage measurable_fst)).inter
      ((hF.compl.preimage measurable_fst).union (hF.preimage measurable_mul))
  have ha : ∀ᵐ x ∂modelFrameHaar, ∀ᵐ g ∂modelFrameHaar, x * g ∈ F ↔ x ∈ F :=
    (Measure.ae_ae_comm hm).mpr (Eventually.of_forall h)
  obtain ⟨x, hx⟩ := ha.exists
  have hc : ∀ᵐ y ∂modelFrameHaar, y ∈ F ↔ x ∈ F :=
    (eventually_mul_left_iff modelFrameHaar x).mp hx
  apply eventuallyEmptyOrUniv_iff.mpr
  by_cases hmem : x ∈ F
  · exact Or.inl ((frame_ae_iff Γ).mpr (hc.mono fun _ h' => h'.mpr hmem))
  exact Or.inr ((frame_ae_iff Γ).mpr (hc.mono fun _ h' => mt h'.mp hmem))

/-- Compact forward visits suffice, with no assumption of finite surface area. -/
theorem nativeGeodesicFlowErgodic_of_visits (Γ : SurfaceGroup)
    (h : ∀ᵐ x ∂modelFrameHaar, ∃ K : Set PSL2, IsCompact K ∧
      ∃ᶠ n : ℕ in atTop, ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∈ K) :
    nativeGeodesicFlowErgodic Γ := by
  have hv : VisitsFrames Γ 1 := by simpa only [VisitsFrames, mul_one] using h
  let := nativeGeodesicFlowAction Γ
  have hc : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by positivity
  change ErgodicSMul (Multiplicative ℝ) (FrameBundle Γ) (nativeLiouvilleMeasure Γ)
  rw [ergodicSMul_iff]
  refine ⟨native_geodesicFlow_action_invariant Γ, ?_⟩
  intro S hS hinv
  rw [nativeLiouvilleMeasure, Measure.ae_ennreal_smul_measure_eq hc]
  apply frame_const_of_fixed hS
  have hg (t : ℝ) : FrameFixed Γ S (motion t) := by
    have hi := hinv (Multiplicative.ofAdd t)
    rw [nativeLiouvilleMeasure, Measure.ae_ennreal_smul_measure_eq hc] at hi
    have ht : ∀ᵐ q ∂frameMeasure Γ, nativeGeodesicFlow Γ t q ∈ S ↔ q ∈ S :=
      hi.mono fun _ he => Iff.of_eq he
    exact (frame_ae_iff Γ).mp ht
  exact frame_fixed_all (hv.fixed_up hS hg) (hv.fixed_dn hS hg) hg

end WP.V5.Local.ConformalWitness.Hopf
