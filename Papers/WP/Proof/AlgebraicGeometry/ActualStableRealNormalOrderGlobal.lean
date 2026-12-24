import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderApart

/-! A test in the marked deck group unchanged under arbitrary FN deformations. -/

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
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

include hL in
theorem value_ne_zero (ha : labelled P a) (hb : labelled P b) (hc : labelled P c)
    (h₁ : apart a b) (h₂ : apart a c) (h₃ : apart b c) :
    value a b c (BorderedWP.toMarkedClass ρ) ≠ 0 := by
  let l := classicalLift (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨z,hz⟩ := ρ.property.core_interior_nonempty
  obtain ⟨A,hA⟩ := runs_label ρ l hL z hz ha
  obtain ⟨B,hB⟩ := runs_label ρ l hL z hz hb
  obtain ⟨K,hK⟩ := runs_label ρ l hL z hz hc
  rw [value_lift ρ l]
  exact run_ne_zero (core_invariant (Deck Γ) l) z hz A (coreDomain_closed _)
    (coreDomain_convex _) (actual_boundary ρ) hA
    ((runs_apart ρ l z hz hA hB).mpr h₁) ((runs_apart ρ l z hz hA hK).mpr h₂)
    ((runs_apart ρ l z hz hB hK).mpr h₃) hB hK

include F hL in
theorem value_sign (ha : labelled P a) (hb : labelled P b) (hc : labelled P c)
    (h₁ : apart a b) (h₂ : apart a c) (h₃ : apart b c)
    (w y : BorderedWP.MarkedClass P L) : 0 < value a b c w ↔ 0 < value a b c y :=
  sign_constant F (fun τ => value_ne_zero τ hL ha hb hc h₁ h₂ h₃) w y

theorem labelled_conj (ha : labelled P a) (d : Deck R.val) : labelled P (d * a * d⁻¹) := by
  obtain ⟨i,u,h⟩ := ha
  refine ⟨i,d * u,?_⟩
  rcases h with rfl|rfl
  · left
    simp only [mul_inv_rev,mul_assoc]
  right
  simp only [mul_inv_rev,mul_assoc]

def passing (a b : Deck R.val) (y : BorderedWP.MarkedClass P L) : Prop :=
  apart a b ∧ ∀ d : Deck R.val, apart a (d * a * d⁻¹) → apart a (d * b * d⁻¹) →
    apart (d * a * d⁻¹) b → apart (d * b * d⁻¹) b →
      (0 < value a (d * a * d⁻¹) b y ↔ 0 < value a (d * b * d⁻¹) b y)

include F hL in
theorem passing_constant (ha : labelled P a) (hb : labelled P b)
    (w y : BorderedWP.MarkedClass P L) : passing a b w ↔ passing a b y := by
  apply and_congr_right
  intro h
  apply forall_congr'
  intro d
  refine imp_congr_right fun h₁ => imp_congr_right fun h₂ => imp_congr_right fun h₃ =>
    imp_congr_right fun h₄ => ?_
  rw [value_sign hL F ha (labelled_conj ha d) hb h₁ h h₃ w y,
    value_sign hL F ha (labelled_conj hb d) hb h₂ h h₄ w y]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
