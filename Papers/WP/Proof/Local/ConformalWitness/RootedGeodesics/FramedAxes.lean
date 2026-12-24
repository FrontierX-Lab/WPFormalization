import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.NativeReframing

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.RootedGeodesics

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking

/-- A literal phase-shifted, deck-translated original primitive axis in the
actual frame h. No new geodesic model or free choice of parametrization. -/
def framedAxis (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (h : PSL2) (d : l.group) (u : PrimitiveAxis (DeckGroup l.group) univ) (s r : ℝ) : ℍ :=
  h⁻¹ • ((d : SL(2, ℝ)) • u.axis (s + r))

/-- The original primitive deck element, conjugated by exactly the same
deck d and frame h that occur in framedAxis. -/
def framedDeck (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [IsCancelSMul l.group ℍ] (h : PSL2) (d : l.group)
    (u : PrimitiveAxis (DeckGroup l.group) univ) : PSL2 :=
  h⁻¹ * (l.equivalence (d * (deckEquiv l.group).symm u.deck * d⁻¹) : PSL2) * h

theorem framedDeck_mem (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [IsCancelSMul l.group ℍ] (h : PSL2) (d : l.group)
    (u : PrimitiveAxis (DeckGroup l.group) univ) :
    framedDeck Gamma l h d u ∈ (reframedSurface Gamma h).val.group := by
  rw [mem_reframedSurface]
  have he : h * framedDeck Gamma l h d u * h⁻¹ =
      (l.equivalence (d * (deckEquiv l.group).symm u.deck * d⁻¹) : PSL2) := by
    unfold framedDeck
    group
  rw [he]
  exact (l.equivalence _).property

theorem framedAxis_isometry (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (h : PSL2) (d : l.group) (u : PrimitiveAxis (DeckGroup l.group) univ) (s : ℝ) :
    Isometry (framedAxis Gamma l h d u s) :=
  (isometry_smul ℍ h⁻¹).comp ((isometry_smul ℍ (d : SL(2, ℝ))).comp
    (u.isometry.comp (isometry_add_left s)))

/-- The full real translation equation uses the SAME actual primitive period
and exactly the SAME original group element; all powers remain in the group. -/
theorem framedAxis_translate (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [IsCancelSMul l.group ℍ] (h : PSL2) (d : l.group)
    (u : PrimitiveAxis (DeckGroup l.group) univ) (s r : ℝ) :
    framedDeck Gamma l h d u • framedAxis Gamma l h d u s r =
      framedAxis Gamma l h d u s (r + u.period) := by
  have ha (z : ℍ) :
      (l.equivalence (d * (deckEquiv l.group).symm u.deck * d⁻¹) : PSL2) •
        ((d : SL(2, ℝ)) • z) =
      (d : SL(2, ℝ)) • ((((deckEquiv l.group).symm u.deck : l.group) : SL(2, ℝ)) • z) := by
    rw [CoherentLift.lift_action]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
  unfold framedDeck framedAxis
  rw [mul_smul, mul_smul, smul_inv_smul, ha, primitive_axis_translate]
  simp only [add_assoc]

/-- Literal original projection graph of every framed point. The d-translate
is removed by the actual original quotient relation, not by a metric guess. -/
theorem framedAxis_projection (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] (h : PSL2) (d : l.group)
    (u : PrimitiveAxis (DeckGroup l.group) univ) (s r : ℝ) :
    projection (reframedSurface Gamma h) (framedAxis Gamma l h d u s r) =
      nativeReframe Gamma h
        (nativeLiftIsometry Gamma l
          (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (u.axis (s + r)))) := by
  rw [nativeLift_projection, nativeReframe_projection]
  unfold framedAxis
  have he := congrArg (nativeLiftIsometry Gamma l)
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul l.group d (u.axis (s + r)))
  have he' : projection Gamma ((d : SL(2, ℝ)) • u.axis (s + r)) =
      projection Gamma (u.axis (s + r)) := by
    simpa only [nativeLift_projection, Subgroup.smul_def] using he
  have hh := congrArg (nativeReframe Gamma h) he'
  simpa only [nativeReframe_projection] using hh

end WP.V5.Local.ConformalWitness.RootedGeodesics
