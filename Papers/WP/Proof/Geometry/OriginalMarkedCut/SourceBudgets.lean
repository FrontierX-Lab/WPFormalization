import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceSlots

/-! True physical area and full-side perimeter on the genuine D component.
No equality to an arbitrary old T.cut, moduli identification or estimate is a
premise. These exact normalizations feed a future genuine-D WP dictionary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal
namespace WP.V5.Stage1.OriginalMarkedCut
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.V5.Spectral
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance sourceBudgetsDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance sourceBudgetsFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "D" => cutData B hc l κ hi hs hd β
local notation "Q" a:max => pieceAt B hc l κ hi hs hd β a

theorem sourceBoundaryCount (a : Fin (D).components) :
    (D).boundaryCount a = (Q a).model.cusps + (Q a).model.boundaries := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (sourceSlotEquiv B hc l κ hi hs hd β a)).symm

/-- The SAME full physical area, retaining actual cusps and all boundary
circles. This is derived from genuine genus and Gauss--Bonnet, not a field. -/
theorem sourceArea_eq (a : Fin (D).components) :
    ((Q a).model.surface.area univ).toReal =
      2 * Real.pi * (2 * ((D).genus a : ℝ) + ((D).boundaryCount a : ℝ) - 2) := by
  have he := (Q a).model.euler_eq
  have heR : ((Q a).model.negativeEuler : ℝ) + 2 =
      2 * ((Q a).model.genus : ℝ) + ((Q a).model.cusps : ℝ) +
        ((Q a).model.boundaries : ℝ) := by exact_mod_cast he
  have hbc := sourceBoundaryCount B hc l κ hi hs hd β a
  have hbcR : ((D).boundaryCount a : ℝ) =
      ((Q a).model.cusps : ℝ) + ((Q a).model.boundaries : ℝ) := by exact_mod_cast hbc
  have hg := pieceAt_genus B hc l κ hi hs hd β a
  rw [hg] at heR
  rw [(Q a).model.gauss_bonnet, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  linarith

/-- The SAME complete physical perimeter. Both sides of a loop contribute
separately. Zero cusp slots add zero and never duplicate a physical edge. -/
theorem sourcePerimeter_eq (a : Fin (D).components) :
    (∑ i : Fin ((D).boundaryCount a),
      (D).boundaryLengths (sourceEdgeLengths B hc l κ) a i) =
      ∑ j : Fin (Q a).model.boundaries, sourceBoundaryPeriods B hc l κ hi hs hd β a j := by
  calc
    _ = ∑ j : Fin ((Q a).model.cusps + (Q a).model.boundaries),
        (D).boundaryLengths (sourceEdgeLengths B hc l κ) a
          (sourceSlotEquiv B hc l κ hi hs hd β a j) :=
      (Equiv.sum_comp (sourceSlotEquiv B hc l κ hi hs hd β a) _).symm
    _ = ∑ j : Fin ((Q a).model.cusps + (Q a).model.boundaries),
        carrierBoundaryLengths (Q a).model.cusps (sourceBoundaryPeriods B hc l κ hi hs hd β a) j := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrFun (sourceSlotEquiv_lengths B hc l κ hi hs hd β a) j
    _ = _ := by simp [carrierBoundaryLengths, Fin.sum_univ_add]

/-- Exact joint scalar normalization for the existing calibrated signed
family bound. No bound on this quantity is assumed. -/
theorem sourceAreaPerimeter_eq (a : Fin (D).components) (R : ℝ) :
    2 * Real.pi * (2 * ((D).genus a : ℝ) + ((D).boundaryCount a : ℝ) - 2) +
        (∑ i : Fin ((D).boundaryCount a),
          (D).boundaryLengths (sourceEdgeLengths B hc l κ) a i) * Real.sinh (R / 2) =
      ((Q a).model.surface.area univ).toReal +
        (∑ j : Fin (Q a).model.boundaries, sourceBoundaryPeriods B hc l κ hi hs hd β a j) *
          Real.sinh (R / 2) := by
  rw [sourcePerimeter_eq, sourceArea_eq]

end WP.V5.Stage1.OriginalMarkedCut
