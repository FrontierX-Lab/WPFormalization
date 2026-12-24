import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCompactCore
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates

/-! Almost every physical normal ray leaves a positive-boundary core for good. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))

open WP.V5.Stage1.FermiCollar

theorem normal_end (s : ℝ) :
    Tendsto (fun t => (fermiPoint t s).im) atTop (𝓝 0) ∧
    Tendsto (fun t => (Real.exp s - (fermiPoint t s).re) / (fermiPoint t s).im)
      atTop (𝓝 0) ∧ Tendsto (fun t => (fermiPoint t s).re) atTop (𝓝 (Real.exp s)) := by
  have hc : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (f := fun t => Real.exp t / 2) (fun t => ?_) ?_
    · rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    exact Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
  have h₁ : Tendsto (fun t => (fermiPoint t s).im) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have h₂ : Tendsto (fun t => (Real.exp s - (fermiPoint t s).re) / (fermiPoint t s).im)
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => ?_
    change Real.exp (-t) = (Real.exp s - Real.exp s * Real.sinh t / Real.cosh t) /
      (Real.exp s / Real.cosh t)
    field_simp
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  refine ⟨h₁, h₂, ?_⟩
  have H := (h₂.mul h₁).const_sub (Real.exp s)
  rw [mul_zero, sub_zero] at H
  exact H.congr fun t => by rw [div_mul_cancel₀ _ (UpperHalfPlane.im_ne_zero _),
    sub_sub_cancel]

theorem eventual_exit (U : Set ℍ) (hc : volume (trapped U) = 0) :
    ∀ᵐ s : ℝ, ∀ᶠ t in atTop, fermiPoint t s ∉ U := by
  have h : volume (Real.log '' (trapped U ∩ Ioi 0)) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · exact fun x hx => (Real.differentiableAt_log (ne_of_gt hx.2)).differentiableWithinAt
    exact measure_mono_null inter_subset_left hc
  filter_upwards [ae_iff.mpr (show volume {s | ¬ s ∉ Real.log '' (trapped U ∩ Ioi 0)} = 0 by
    simpa only [not_not, Set.ofPred_mem_eq] using h)] with s hs
  by_contra hh
  have h₀ : ∀ n : ℕ, ∃ t : ℝ, n ≤ t ∧ fermiPoint t s ∈ U := by
    intro n
    by_contra! hn
    exact hh ((eventually_ge_atTop (n : ℝ)).mono hn)
  choose t ht hu using h₀
  have h' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨h₁, h₂, h₃⟩ := normal_end s
  exact hs ⟨Real.exp s, ⟨⟨fun n => fermiPoint (t n) s, hu, h₃.comp h', h₁.comp h', h₂.comp h'⟩,
    Real.exp_pos s⟩, Real.log_exp s⟩

theorem actual_exit (hL : ∀ i, 0 < L i) (P₀ : SL(2, ℝ)) (hP₀ : ∀ z ∈ C, 0 ≤ (P₀⁻¹ • z).re) :
    ∀ᵐ s : ℝ, ∀ᶠ t in atTop, P₀ • fermiPoint t s ∉ C := by
  obtain ⟨K, hK, H⟩ := core_compact ρ hL
  let T := (fun z : ℍ => P₀ • z) ⁻¹' C
  let E : ℍ ≃ₜ ℍ := Homeomorph.smul (P₀⁻¹ : SL(2, ℝ))
  apply eventual_exit T
  apply trapped_null T (E '' K) (hK.image E.continuous)
  intro z hz
  obtain ⟨A, ha, hb⟩ := H (P₀ • z) hz
  refine ⟨P₀⁻¹ * A * P₀, ?_, ?_⟩
  · rw [mul_smul, mul_smul]
    exact mem_image_of_mem E ha
  · intro p hp
    rw [mul_smul, mul_smul]
    exact hP₀ _ (hb _ hp)

end WP.Geometry.HyperbolicGaps.Normal
