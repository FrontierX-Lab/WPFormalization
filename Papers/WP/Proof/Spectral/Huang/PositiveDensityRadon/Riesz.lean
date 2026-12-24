import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Restriction

/-! Mathlib M.Riesz positive extension and real RMK, applied to the
GENUINE compact smooth subspace on (1,infinity). No new classical leaf. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PositiveDensityRadon
open PositiveDensityLimit CriticalMeanProof Set MeasureTheory TopologicalSpace
open scoped _root_.Topology CompactlySupported

lemma positive_smooth_extension (L : MultiplierTest →ₗ[ℝ] ℝ)
    (hL : ∀ phi : MultiplierTest,(∀ x : ℝ,0≤phi x)→0≤L phi) :
    ∃ G : C_c(AboveOne,ℝ) →ₚ[ℝ] ℝ,∀ phi : MultiplierTest,G (smoothRestriction phi)=L phi := by
  let cone : PointedCone ℝ C_c(AboveOne,ℝ) :=
    { carrier := {f | ∀ x : AboveOne,0≤f x}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
      smul_mem' := fun r _ hf x => mul_nonneg r.property (hf x) }
  let e := LinearEquiv.ofInjective smoothRestriction smoothRestriction_injective
  let p : C_c(AboveOne,ℝ) →ₗ.[ℝ] ℝ := ⟨smoothRestriction.range,L.comp e.symm.toLinearMap⟩
  have hnonneg : ∀ x : p.domain,(x : C_c(AboveOne,ℝ))∈cone→0≤p x := by
    intro x hx
    apply hL (e.symm x)
    apply (smoothRestriction_nonneg_iff _).mp
    intro y
    have he : smoothRestriction (e.symm x)=x := LinearEquiv.ofInjective_symm_apply smoothRestriction x
    rw [he]
    exact hx y
  have hdense : ∀ y : C_c(AboveOne,ℝ),∃ x : p.domain,
      (x : C_c(AboveOne,ℝ))+y∈cone := by
    intro y
    obtain ⟨phi,hphi⟩ := smoothRestriction_order_cofinal y
    refine ⟨e phi,?_⟩
    exact hphi
  obtain ⟨g,hg,hpos⟩ := riesz_extension (cone) p hnonneg hdense
  let G : C_c(AboveOne,ℝ) →ₚ[ℝ] ℝ :=
    { g with
      monotone' := by
        intro f h hfh
        have hp := hpos (h-f) (fun x => sub_nonneg.mpr (hfh x))
        rw [g.map_sub] at hp
        exact sub_nonneg.mp hp }
  refine ⟨G,?_⟩
  intro phi
  have hh := hg (e phi)
  change g (smoothRestriction phi)=L (e.symm (e phi)) at hh
  change g (smoothRestriction phi)=L phi
  simpa only [LinearEquiv.symm_apply_apply] using hh

/-- A positive linear smooth-test functional has a genuine positive Radon
measure, using only two already proved Mathlib Riesz theorems. Uniqueness
on smooth tests is a separate obligation, not falsely inferred from the
arbitrary positive extension. -/
theorem positive_smooth_functional_has_radon (L : MultiplierTest →ₗ[ℝ] ℝ)
    (hL : ∀ phi : MultiplierTest,(∀ x : ℝ,0≤phi x)→0≤L phi) :
    ∃ mu : Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=L phi := by
  let : LocallyCompactSpace AboveOne := isOpen_Ioi.locallyCompactSpace
  obtain ⟨G,hG⟩ := positive_smooth_extension L hL
  obtain ⟨mu,hmu,_hunique⟩ := WP.V5.Stage1.PositiveRiesz.positive_riesz_representation_proved G
  refine ⟨mu,hmu.1,hmu.2.1,?_⟩
  intro phi
  exact (hmu.2.2 (smoothRestriction phi)).trans (hG phi)

end WP.V5.Spectral.PositiveDensityRadon
