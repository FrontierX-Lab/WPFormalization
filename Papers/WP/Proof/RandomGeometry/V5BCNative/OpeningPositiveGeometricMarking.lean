import Papers.WP.Proof.Local.CoreMarking.OrientedFiniteEnds
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveCuspExhaustion

/-! All geometric end hypotheses of ordinary finite-end marking are
verified on the same positive finite fold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreMarking WP.V5.Local.Joint
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening WP.V5.DenseGeometry
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCusps

/-- The actual degree-one fold satisfies the ordinary marked
finite-end realization theorem. The orientation is pinned by
an unchanged finite nontarget parabolic matrix. -/
theorem actual_positive_opening_geometric_marking (hClassical : ClassicalOrientedFiniteEndsMarking)
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    HasGeometricMarking (openingOldReference R) (openingFoldRepresentation R d hd.le) := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
  let l := openingFoldCoherentLift R.geometry.atlas d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let e := openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd.le
  let P := R.cusps.peripheral
  let hfg := openingFoldSurfaceGroup_fg R d hd.le
  let hnc := openingFoldSurfaceGroup_noncyclic R d hd.le
  let C := CoreCover.coreDomain (Deck Γ)
  have hCore := actual_positive_opening_core_topology t R hd
  dsimp only at hCore
  have hC : Nat.card (ParabolicCuspClass l.group) = t.val.1.numLeaves+1 := hCore.2.2.1
  have hBoundaryCount : Nat.card (ConnectedComponents (boundary l.group C)) = 1 := hCore.1
  refine hClassical (openingOldReference R) P Γ l e hfg hnc ?_ ?_ ?_
  · change Nat.card (ParabolicCuspClass l.group) + Nat.card (ConnectedComponents (boundary l.group C)) =
      t.val.1.numLeaves + 2
    rw [hC,hBoundaryCount]
  · intro i
    by_cases hi : i = 0
    · subst i
      have hTarget : (e (P.generator 0) : PSL2) = QuotientGroup.mk (openingMatrix d) := by
        simpa [e,P] using actual_opening_nonorigin_labelled_generators R d hd.le 0
      rw [hTarget]
      exact Or.inr ⟨(isAxial_mk_iff _).mpr (openingMatrix_hyperbolic hd),
        actual_opened_target_axis_on_convex_core_frontier R.geometry.atlas hd⟩
    · exact Or.inl (actual_opening_retained_label_parabolic t R d hd.le i hi)
  · have hN := t.val.1.numLeaves_pos
    let j : Fin (t.val.1.numLeaves+1) := ⟨1,by omega⟩
    let i : Fin (t.val.1.numLeaves+2) := ⟨j.val,by omega⟩
    have hj : j ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      change 1 = 0 at hv
      omega
    refine ⟨i,?_⟩
    have he := actual_opening_nonorigin_labelled_generators R d hd.le j
    dsimp only at he
    exact he.trans (ite_eq_right hj)

/-- A literal positive fixed-length marked representation of the
original degree-one fold, conditional only on registered classical
geometry and the explicit ordinary finite-end marking input. -/
def actualPositiveOpeningMarkedRepresentation (hClassical : ClassicalOrientedFiniteEndsMarking)
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {L : ℝ} (hL : 0 < L) :
    BorderedWP.MarkedRepresentation (R:=openingOldReference R) R.cusps.peripheral
      (oneBoundaryLengths (t.val.1.numLeaves+2) L) :=
  ⟨openingFoldRepresentation R (openingStrength L) (openingStrength_pos hL).le,
    (actual_opening_mixed_admissible_iff_marking t R hL).mpr
      (actual_positive_opening_geometric_marking hClassical t R (openingStrength_pos hL))⟩

end WP.V5.Brownian.BC.OpeningHead
