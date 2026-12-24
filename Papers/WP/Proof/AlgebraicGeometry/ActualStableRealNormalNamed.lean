import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMoved

/-! Every wall is an actual labelled cuff with its marked primitive generator. -/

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

theorem cuff_exists (o : ℍ) (ho : o ∈ interior C) (j : BoundaryWall C) :
    ∃ (i : Fin n) (hi : 0 < L i) (g : l.group), j = move hG g (cuffWall ρ i hi) := by
  have hz := start_mem o ho j 0
  obtain ⟨i, a, y, hy, he⟩ := (actual_marked_reference_cuff_frontier_of_lift P L ρ l).2 _
    (j.property.choose_spec.2 hz)
  obtain ⟨g, rfl⟩ := l.equivalence.surjective a
  rw [WP.V5.Stage1.CoherentLift.lift_action] at he
  refine ⟨i.val, i.property, g, ?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (boundaryWall_disjoint _ (actual_boundary ρ) _ _ hn) hz ⟨y, hy, he⟩

theorem cuff_generator (o : ℍ) (ho : o ∈ interior C)
    (i : Fin n) (hi : 0 < L i) (g : l.group)
    {u : l.group} {x : ℝ}
    (hu : same (matrix o ho (move hG g (cuffWall ρ i hi)) u) (diagonal x))
    (hx : |x| = L i) :
    labelled P ((δ).symm u) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let a := positiveFrickeNativeAxis ρ l ⟨i, hi⟩
  let b := fun s => (g : SL(2, ℝ)) • a.axis s
  let d := δ (P.generator i)
  have he : range a.axis = (cuffWall ρ i hi).val := by
    let c := axisToPSL Γ l a
    change range c.axis = axisSet (ρ.val.hom (P.generator i))
    rw [← axisSet_eq_range c.deck c.axis c.isometry c.period c.period_pos c.translates]
    exact congrArg axisSet (positiveFrickeNativeAxis_deck ρ l ⟨i, hi⟩)
  have hr : range b = (move hG g (cuffWall ρ i hi)).val := by
    change range ((fun z : ℍ => (g : SL(2, ℝ)) • z) ∘ a.axis) = _
    rw [range_comp, he]
    rfl
  have hb : Isometry b := (isometry_smul ℍ (g : SL(2, ℝ))).comp a.isometry
  have ht (s : ℝ) : ((g * d * g⁻¹ : l.group) : SL(2, ℝ)) • b s = b (s + a.period) := by
    have h : (deckEquiv l.group d).val (a.axis s) = a.axis (s + a.period) := a.translates s
    rw [deckEquiv_apply] at h
    simp only [b, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
    exact congrArg (fun z : ℍ => (g : SL(2, ℝ)) • z) h
  have hp : a.period = L i := positiveFrickeNativeAxis_period ρ l ⟨i, hi⟩
  refine ⟨i, (δ).symm g, ?_⟩
  rcases same_primitive o ho _ hb hr ht hu (by rw [hp, abs_of_pos hi, hx]) with h|h
  · left
    rw [h, map_mul, map_mul, map_inv, show (δ).symm d = P.generator i from
      (δ).symm_apply_apply _]
  right
  rw [h, mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, map_mul, map_mul, map_inv, map_inv,
    show (δ).symm d = P.generator i from (δ).symm_apply_apply _]

end WP.Geometry.HyperbolicGaps.Normal
