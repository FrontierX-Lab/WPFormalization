import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPropagation
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount

/-! Marked peripheral generators encode at most two length profiles. -/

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

def labelled (P : PeripheralSystem R.val n) (t : Deck R.val) :=
  ∃ i, ∃ d : Deck R.val,
    t = d * P.generator i * d⁻¹ ∨ t = d * (P.generator i)⁻¹ * d⁻¹

variable {a b : Deck R.val}

theorem profile (ha : labelled P a) (hb : labelled P b) (hc : labelled P (b⁻¹ * a))
    (L : Fin n → ℝ) :
    ∃ (u v w : ℝ) (A B : MarkedRepresentation P L → SL(2, ℝ)),
    ∀ ρ, φ (A ρ) = ρ.val.hom a ∧ φ (B ρ) = ρ.val.hom b ∧
      tau (A ρ) = u ∧ tau (B ρ) = v ∧ |tau (A ρ * (B ρ)⁻¹)| = w := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  choose A ha ha' using fun ρ : MarkedRepresentation P L =>
    exists_positive_peripheral_lift ρ i a hi
  choose B hb hb' using fun ρ : MarkedRepresentation P L =>
    exists_positive_peripheral_lift ρ j b hj
  refine ⟨2 * Real.cosh (L i / 2), 2 * Real.cosh (L j / 2), 2 * Real.cosh (L k / 2),
    A, B, fun ρ => ⟨ha ρ, hb ρ, ?_, ?_, ?_⟩⟩
  · simpa only [Matrix.trace_fin_two, tau] using ha' ρ
  · simpa only [Matrix.trace_fin_two, tau] using hb' ρ
  have he : φ ((B ρ)⁻¹ * A ρ) = ρ.val.hom (b⁻¹ * a) := by
    rw [map_mul, map_mul, map_inv, map_inv]
    exact congrArg₂ _ (congrArg Inv.inv (hb ρ)) (ha ρ)
  have ht := peripheral_abs_trace ρ k _ hk _ he
  rw [tau_swap (B ρ)⁻¹ (A ρ)]
  simpa only [Matrix.trace_fin_two, tau] using ht

theorem actual_axial (hL : ∀ i, 0 < L i) (ρ : MarkedRepresentation P L)
    (t : Deck R.val) (ht : t ≠ 1) : IsAxial (ρ.val.hom t) := by
  have hn : ρ.val.hom t ≠ 1 :=
    fun e => ht (ρ.property.faithful (e.trans ρ.val.hom.map_one.symm))
  by_contra h
  have hp := (parabolic_iff_not_axial_of_deck (markedImage ρ) _
    (show ρ.val.hom t ∈ Deck (markedImage ρ) from ⟨t, rfl⟩) hn).mpr h
  obtain ⟨i, _, _, hi, _⟩ := (ρ.property.cusps _).mp hp
  exact (hL i).ne' hi

theorem axial_read (X : SL(2, ℝ)) {p : PSL2} (h : φ X = p) (hp : IsAxial p) :
    physicalLength p = traceLength X := by
  rw [← h] at hp ⊢
  exact translationLength_eq_traceLength X ((isAxial_mk_iff X).mp hp)

end WP.Geometry.HyperbolicGaps.Normal
