import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderGlobal

/-! Active ordinary gaps are intrinsic to the two marked boundary words. -/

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

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

include hL in
theorem runs_conj (ha : labelled P a) (hA : Runs o ho A (δ a)) (d : Deck R.val) :
    Runs o ho (move hG (δ d) A) (δ (d * a * d⁻¹)) := by
  obtain ⟨K,hK⟩ := runs_label ρ l hL o ho (labelled_conj ha d)
  rwa [wall_translate ρ l (d := d) (axis_runs ρ l o ho hA) (axis_runs ρ l o ho hK) rfl]

include hL in
theorem active_passing (ha : labelled P a) (hb : labelled P b)
    (hA : Runs o ho A (δ a)) (hB : Runs o ho B (δ b)) :
    active (event hG o ho A) B ↔ passing a b (BorderedWP.toMarkedClass ρ) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨i,hi⟩ := wall_period ρ l o ho A
  rw [active_iff_uncrossed hG o ho A (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hi, uncrossed, passing, ← runs_apart ρ l o ho hA hB]
  apply and_congr_right
  intro h
  rw [(δ).surjective.forall]
  apply forall_congr'
  intro d
  have hD := runs_conj ρ l hL o ho ha hA d
  have hE := runs_conj ρ l hL o ho hb hB d
  rw [← runs_apart ρ l o ho hA hD, ← runs_apart ρ l o ho hA hE,
    ← runs_apart ρ l o ho hD hB, ← runs_apart ρ l o ho hE hB]
  refine imp_congr_right fun h₁ => imp_congr_right fun h₂ => imp_congr_right fun h₃ =>
    imp_congr_right fun h₄ => ?_
  rw [value_lift ρ l, value_lift ρ l]
  exact sign_test hG o ho A (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hA h₁ h h₂ h₃ h₄ hD hB hE

include F hL in
theorem active_fixed (ha : labelled P a) (hb : labelled P b)
    (hA : Runs o ho A (δ a)) (hB : Runs o ho B (δ b)) (y : BorderedWP.MarkedClass P L) :
    active (event hG o ho A) B ↔ passing a b y :=
  (active_passing ρ l hL o ho ha hb hA hB).trans (passing_constant hL F ha hb _ y)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
