import Papers.WP.Proof.Geometry.OriginalMarkedCut.Profiles
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! Genuine cut boundary coordinates, retaining every labelled cusp and every
formal half-side. This is a vector permutation, not a claimed G-moduli or WP
measure permutation and not a marking/classification input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.OriginalMarkedCut
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.V5.Spectral
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance sourceSlotsDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance sourceSlotsFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "D" => cutData B hc l κ hi hs hd β
local notation "Q" a:max => pieceAt B hc l κ hi hs hd β a

/-- Physical length for each original cut edge, not a new numeric tag. -/
def sourceEdgeLengths : Fin k → ℝ := fun i => B.curves.length (sourceCurve B hc l κ i)

/-- Physical periods of ALL actual component boundary circles. Parallel
sides stay distinct, including the two sides of a nonseparating edge. -/
def sourceBoundaryPeriods (a : Fin (D).components) : Fin (Q a).model.boundaries → ℝ :=
  fun j => (Q a).model.curves.length ((Q a).boundary.curve j)

/-- Explicit cusp-first ordering of the genuine component's own labels. -/
def sourceSlotEquiv (a : Fin (D).components) :
    Fin ((Q a).model.cusps + (Q a).model.boundaries) ≃ Fin ((D).boundaryCount a) :=
  (finSumFinEquiv : Fin (Q a).model.cusps ⊕ Fin (Q a).model.boundaries ≃
    Fin ((Q a).model.cusps + (Q a).model.boundaries)).symm.trans
      ((Equiv.sumCongr (cuspEquiv B hc l κ hi hs hd β a)
        (halfSideEquiv B hc l κ hi hs hd β a)).trans (@Fintype.equivFin ((D).Boundary a) (MulticurveCutData.instFintypeBoundary (D) a)))

@[simp] theorem sourceEdgeLengths_pos (i : Fin k) : 0 < sourceEdgeLengths B hc l κ i :=
  (B.curves.representative _).period_pos

@[simp] theorem sourceBoundaryPeriods_pos (a : Fin (D).components)
    (j : Fin (Q a).model.boundaries) :
    0 < sourceBoundaryPeriods B hc l κ hi hs hd β a j :=
  ((Q a).model.curves.representative _).period_pos

/-- The actual all-side vector becomes precisely the paper's cusp-first
carrier vector under the EXPLICIT permutation, with no WP naturality claim. -/
theorem sourceSlotEquiv_lengths (a : Fin (D).components) :
    (D).boundaryLengths (sourceEdgeLengths B hc l κ) a ∘
      sourceSlotEquiv B hc l κ hi hs hd β a =
      carrierBoundaryLengths (Q a).model.cusps (sourceBoundaryPeriods B hc l κ hi hs hd β a) := by
  let x := sourceEdgeLengths B hc l κ
  have hmap (b : (D).Boundary a) :
      (D).boundaryLengths x a ((@Fintype.equivFin ((D).Boundary a) (MulticurveCutData.instFintypeBoundary (D) a)) b) =
        Sum.elim (fun _ => (0 : ℝ)) (fun e => x e.val.1) b := by
    have he := (@Fintype.equivFin ((D).Boundary a) (MulticurveCutData.instFintypeBoundary (D) a)).symm_apply_apply b
    have hsplit (i : Fin ((D).boundaryCount a)) :
        (D).boundaryLengths x a i = Sum.elim (fun _ => (0 : ℝ))
          (fun e => x e.val.1) ((@Fintype.equivFin ((D).Boundary a) (MulticurveCutData.instFintypeBoundary (D) a)).symm i) := by
      unfold MulticurveCutData.boundaryLengths
      generalize (@Fintype.equivFin ((D).Boundary a) (MulticurveCutData.instFintypeBoundary (D) a)).symm i = q
      cases q <;> rfl
    exact (hsplit _).trans (congrArg (Sum.elim (fun _ => (0 : ℝ)) (fun e => x e.val.1) : (D).Boundary a → ℝ) he)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · convert hmap (Sum.inl ((cuspEquiv B hc l κ hi hs hd β a) j)) using 1 <;>
      simp only [x, Function.comp_apply, sourceSlotEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        carrierBoundaryLengths, Fin.append_left, Sum.elim_inl]; rfl
  · convert (hmap (Sum.inr ((halfSideEquiv B hc l κ hi hs hd β a) j))).trans
      (slot_period B hc l κ hi hs hd β a j).symm using 1 <;>
      simp only [x, sourceBoundaryPeriods, Function.comp_apply, sourceSlotEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        carrierBoundaryLengths, Fin.append_right]; rfl

/-- No positivity at zero cusp slots is invented. -/
theorem sourceBoundaryVector_nonnegative (a : Fin (D).components) :
    ∀ i, 0 ≤ (D).boundaryLengths (sourceEdgeLengths B hc l κ) a i := by
  intro i
  unfold MulticurveCutData.boundaryLengths
  generalize (@Fintype.equivFin ((D).Boundary a) (MulticurveCutData.instFintypeBoundary (D) a)).symm i = b
  cases b with
  | inl j => exact le_rfl
  | inr e => exact (sourceEdgeLengths_pos B hc l κ e.val.1).le

end WP.V5.Stage1.OriginalMarkedCut
