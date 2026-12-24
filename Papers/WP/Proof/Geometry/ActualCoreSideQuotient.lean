import Papers.WP.Proof.Geometry.ActualRestrictedDirichletProjection

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (Y : Set (OrbitSurface Γ))

/-- Restrict the original partial side maps, without adding an orbit/fiber premise. -/
def actualRestrictedSideStep (a b : actualRestrictedKleinCell Γ o Y F hD) : Prop :=
  actualSideStep Γ o F hD hf a.val b.val

/-- Every ambient chain whose endpoints lie over Y lifts step by step: intermediate
points stay in the same true projection fiber, since every original generator does. -/
theorem actual_sideEqv_restrict_lift {a b : actualKleinCell Γ o F}
    (h : EqvGen (actualSideStep Γ o F hD hf) a b) :
    ∀ (ha : actualKleinProjection Γ o F hD a ∈ Y)
      (hb : actualKleinProjection Γ o F hD b ∈ Y),
      EqvGen (actualRestrictedSideStep Γ hf o F hD Y) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel a b h => intro ha hb; exact EqvGen.rel _ _ h
  | refl a => intro ha hb; exact EqvGen.refl _
  | symm a b h ih => intro ha hb; exact EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab hbc ihab ihbc =>
    intro ha hc
    have hb : actualKleinProjection Γ o F hD b ∈ Y :=
      (actualSideEqv_projection Γ o F hD hf hab) ▸ ha
    exact EqvGen.trans _ _ _ (ihab ha hb) (ihbc hb hc)

/-- Exact restricted side-generated equivalence equals the true restricted fiber. -/
theorem actual_restricted_sideEqv_iff_projection
    (w w' : actualRestrictedKleinCell Γ o Y F hD) :
    EqvGen (actualRestrictedSideStep Γ hf o F hD Y) w w' ↔
      actualRestrictedKleinProjection Γ o Y F hD w =
        actualRestrictedKleinProjection Γ o Y F hD w' := by
  constructor
  · intro h
    have hab : EqvGen (actualSideStep Γ o F hD hf) w.val w'.val := by
      induction h with
      | rel _ _ h => exact EqvGen.rel _ _ h
      | refl _ => exact EqvGen.refl _
      | symm _ _ _ ih => exact EqvGen.symm _ _ ih
      | trans _ _ _ _ _ hab hbc => exact EqvGen.trans _ _ _ hab hbc
    exact Subtype.ext (actualSideEqv_projection Γ o F hD hf hab)
  · intro hp
    have hab := (actual_sideEqv_iff_projection Γ hf o F hD w.val w'.val).mpr
      (congrArg Subtype.val hp)
    exact actual_sideEqv_restrict_lift Γ hf o F hD Y hab w.property w'.property

/-- The genuine restricted original edge-gluing relation. -/
def actualRestrictedSideGluingSetoid : Setoid (actualRestrictedKleinCell Γ o Y F hD) :=
  EqvGen.setoid (actualRestrictedSideStep Γ hf o F hD Y)

/-- For every actual surface subset Y, the original restricted side quotient is Y
with its subspace topology, because the restricted map is closed and surjective. -/
def actualRestrictedSideGluingHomeomorph :
    Quotient (actualRestrictedSideGluingSetoid Γ hf o F hD Y) ≃ₜ Y :=
  (Homeomorph.Quotient.congrRight
    (r := actualRestrictedSideGluingSetoid Γ hf o F hD Y)
    (r' := Setoid.ker (actualRestrictedKleinProjection Γ o Y F hD))
    (actual_restricted_sideEqv_iff_projection Γ hf o F hD Y)).trans
      (Topology.IsQuotientMap.homeomorph
        (f := ⟨actualRestrictedKleinProjection Γ o Y F hD,
          (isQuotientMap_actualRestrictedKleinProjection Γ o Y F hD).continuous⟩)
        (isQuotientMap_actualRestrictedKleinProjection Γ o Y F hD))

theorem actualRestrictedSideGluingHomeomorph_mk (w : actualRestrictedKleinCell Γ o Y F hD) :
    actualRestrictedSideGluingHomeomorph Γ hf o F hD Y
      (Quotient.mk (actualRestrictedSideGluingSetoid Γ hf o F hD Y) w) =
        actualRestrictedKleinProjection Γ o Y F hD w := rfl

/-- The original deep truncation parameter δ is unchanged; its cusp definition keeps
its original threshold |q|/(2*sinh δ). No cap/Jordan or CW description is assumed. -/
def actualDeepCoreSideGluingHomeomorph (δ : ℝ) :
    Quotient (actualRestrictedSideGluingSetoid Γ hf o F hD
      (deepParabolicTruncation Γ δ)) ≃ₜ deepParabolicTruncation Γ δ :=
  actualRestrictedSideGluingHomeomorph Γ hf o F hD (deepParabolicTruncation Γ δ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The restricted open Klein domain is literally the Klein image of the original
Dirichlet lift of the deep core, rather than an assumed full cap region. -/
theorem klein_image_deepCoreLift (δ : ℝ) :
    klein '' dirichletLift Γ o (deepParabolicTruncation Γ δ) =
      (Subtype.val : actualKleinCell Γ o F → ℂ) ''
        actualRestrictedKleinCell Γ o (deepParabolicTruncation Γ δ) F hD :=
  klein_image_dirichletLift_eq_restricted Γ o (deepParabolicTruncation Γ δ) F hD

include hf in
/-- Compactness is asserted only for the actual positive-depth finite-area core. -/
theorem isCompact_klein_deepCoreLift (δ : ℝ) (hδ : 0 < δ) :
    IsCompact (klein '' dirichletLift Γ o (deepParabolicTruncation Γ δ)) :=
  (isCompact_dirichletLift Γ o _ (isCompact_deepParabolicTruncation Γ hf δ hδ)).image
    continuous_klein

/-- The same actual original Γ constructs the finite comparison data and its true
core quotient homeomorphism, and the original lifted core is genuinely compact. -/
theorem exists_actual_deepCore_side_gluing_homeomorph (δ : ℝ) (hδ : 0 < δ) :
    ∃ (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F),
      Nonempty (Quotient (actualRestrictedSideGluingSetoid Γ hf o F hD
        (deepParabolicTruncation Γ δ)) ≃ₜ deepParabolicTruncation Γ δ) ∧
      IsCompact (klein '' dirichletLift Γ o (deepParabolicTruncation Γ δ)) := by
  obtain ⟨o, _, F, hD, _⟩ := exists_actual_global_klein_polygon Γ hf
  exact ⟨o, F, hD, ⟨actualDeepCoreSideGluingHomeomorph Γ hf o F hD δ⟩,
    isCompact_klein_deepCoreLift Γ hf o δ hδ⟩

end WP.Geometry.HyperbolicDirichlet
