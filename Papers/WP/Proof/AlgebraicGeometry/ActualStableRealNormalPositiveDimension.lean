import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalProfile
import Papers.WP.Proof.Local.BorderedWP.Coordinates

/-! Positive Fenchel–Nielsen dimension excludes a generating peripheral triple. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ}

local notation "φ" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {a b : Deck R.val}

theorem two_lengths (hL : ∀ i, 0 < L i)
    (ha : labelled P a) (hb : labelled P b) (hc : labelled P (b⁻¹ * a))
    (h : Subgroup.closure ({a, b} : Set (Deck R.val)) = ⊤) :
    ∃ p : MarkedRepresentation P L → Bool, ∀ ρ σ, p ρ = p σ →
      ∀ t : Deck R.val, physicalLength (ρ.val.hom t) = physicalLength (σ.val.hom t) := by
  obtain ⟨u, v, w, A, B, hs⟩ := profile ha hb hc L
  let f (ρ : MarkedRepresentation P L) := tau (A ρ * (B ρ)⁻¹)
  refine ⟨fun ρ => decide (0 ≤ f ρ), fun ρ σ he t => ?_⟩
  by_cases ht : t = 1
  · rw [ht, map_one, map_one]
  obtain ⟨hA, hB, hu, hv, hw⟩ := hs ρ
  obtain ⟨hC, hD, hu', hv', hw'⟩ := hs σ
  have hf : f ρ = f σ := by
    have hh : |f ρ| = |f σ| := hw.trans hw'.symm
    by_cases hρ : 0 ≤ f ρ
    · have hσ : 0 ≤ f σ := of_decide_eq_true (he.symm.trans (decide_eq_true hρ))
      rwa [abs_of_nonneg hρ, abs_of_nonneg hσ] at hh
    have hσ : ¬ 0 ≤ f σ := fun hσ => hρ (of_decide_eq_true (he.trans (decide_eq_true hσ)))
    rwa [abs_of_neg (not_le.mp hρ), abs_of_neg (not_le.mp hσ), neg_inj] at hh
  have he' : tau (A ρ * B ρ) = tau (A σ * B σ) := by
    rw [show f ρ = _ from tau_inverse (A ρ) (B ρ),
      show f σ = _ from tau_inverse (A σ) (B σ), hu, hu', hv, hv'] at hf
    linarith only [hf]
  obtain ⟨X, Y, hX, hY, hxy⟩ := propagated h ρ.val.hom σ.val.hom
    hA hB hC hD (hu.trans hu'.symm) (hv.trans hv'.symm) he' t
  rw [axial_read X hX (actual_axial hL ρ t ht), axial_read Y hY (actual_axial hL σ t ht)]
  unfold traceLength
  simp only [Matrix.trace_fin_two]
  unfold tau at hxy
  rw [hxy]

theorem positive_dimension {g : ℕ} {D : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates D L)
    (hL : ∀ i, 0 < L i) (hd : 0 < pantsDimension g n)
    (ha : labelled P a) (hb : labelled P b) (hc : labelled P (b⁻¹ * a)) :
    Subgroup.closure ({a, b} : Set (Deck R.val)) ≠ ⊤ := by
  intro h
  obtain ⟨p, hp⟩ := two_lengths hL ha hb hc h
  let i : Fin (pantsDimension g n) := ⟨0, hd⟩
  have hs (k : ℕ) : ∃ ρ : MarkedRepresentation P L,
      physicalLength (ρ.val.hom (D.axis i).deck) = k + (1 : ℝ) := by
    let y : PositiveFNDomain g n := ⟨(fun _ => k + (1 : ℝ), fun _ => 0), fun _ => by
      dsimp
      positivity⟩
    obtain ⟨ρ, he⟩ := Quot.exists_rep (F.chart.symm y)
    change BorderedWP.toMarkedClass ρ = _ at he
    refine ⟨ρ, ?_⟩
    rw [← F.actualLength, he, F.chart.apply_symm_apply]
  choose r hr using hs
  have hi : Function.Injective (fun k : ℕ => p (r k)) := by
    intro k m e
    have hu := hp _ _ e (D.axis i).deck
    rw [hr, hr] at hu
    exact_mod_cast add_right_cancel hu
  let _ : Finite ℕ := Finite.of_injective _ hi
  exact not_finite ℕ

end WP.Geometry.HyperbolicGaps.Normal
