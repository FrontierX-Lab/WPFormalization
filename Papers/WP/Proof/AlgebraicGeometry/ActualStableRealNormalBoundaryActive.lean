import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalAxisPeriod

/-! The actual period and first-contact identity on each positive marked boundary. -/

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

theorem actual_period (o : ℍ) (ho : o ∈ interior C) (i : Fin n) (hi : 0 < L i) :
    period o ho (cuffWall ρ i hi) l.group (L i) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let a := positiveFrickeNativeAxis ρ l ⟨i, hi⟩
  have he : range a.axis = (cuffWall ρ i hi).val := by
    let b := axisToPSL Γ l a
    change range b.axis = axisSet (ρ.val.hom (P.generator i))
    rw [← axisSet_eq_range b.deck b.axis b.isometry b.period b.period_pos b.translates]
    exact congrArg axisSet (positiveFrickeNativeAxis_deck ρ l ⟨i, hi⟩)
  have h := native_period o ho _ a he
  rwa [show a.period = L i from positiveFrickeNativeAxis_period ρ l ⟨i, hi⟩] at h

theorem actual_active (hL : ∀ i, 0 < L i) (o : ℍ) (ho : o ∈ interior C)
    (i : Fin n) :
    ∀ᵐ s : ℝ, ∃! j, s ∈ gap hG o ho (cuffWall ρ i (hL i)) j := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let W := cuffWall ρ i (hL i)
  have hc := coreDomain_closed (Deck Γ)
  have hv := coreDomain_convex (Deck Γ)
  have hb := actual_boundary ρ
  have hx := actual_period ρ l o ho i (hL i)
  have H := regular_event hG o ho W hc hv hb
  filter_upwards [actual_shadows ρ hL o ho W] with s hs
  obtain ⟨j, hj, _⟩ := hs
  have hn : W ≠ j := by
    intro h
    rw [← h, shadow_self] at hj
    exact hj
  obtain ⟨v, hv', h⟩ := (wall_region o ho W j hc hv hb hn s).mpr hj
  obtain ⟨k, hk⟩ := H.exists_first (i := j) (s := s) ⟨v, hn, hv', Or.inl h⟩
  let j' : awake hG o ho W := ⟨k, s, hk⟩
  have hj' : s ∈ gap hG o ho W j' := ⟨hk.choose, hk.choose_spec.1⟩
  exact ⟨j', hj', fun k' hk' => (gap_disjoint hG o ho W hc hv hb hx).eq
    (not_disjoint_iff.mpr ⟨s, hk', hj'⟩)⟩

end WP.Geometry.HyperbolicGaps.Normal
