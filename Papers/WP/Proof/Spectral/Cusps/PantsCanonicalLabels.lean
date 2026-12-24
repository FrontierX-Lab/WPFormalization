import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry

/-! The canonical planar-side statistic records a side only in positive genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open scoped UpperHalfPlane MatrixGroups

/-- On the selected marked quotient the option is evaluated on actual unoriented classes. -/
theorem actual_labelled_planar_genus_pos (g n : ℕ) (st : Stable g n)
    (X : actualWPModuli g n (fun _ => 0)) :
    ∀ γ : ((actualWPCofiniteCurveData g n).model X).curves.Primitive,
      ∀ S : Finset (Fin n), (actualWPCofiniteCurveData g n).planarSide (x := X) γ = some S →
      0 < g := by
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let R := actualWPReference g n st
  let l := surfaceLift R.val
  let : DiscreteTopology l.group := lift_discrete (Deck R.val) l
  let : IsCancelSMul (Deck R.val) ℍ :=
    native_free_of_torsionFree (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
  unfold actualWPCofiniteCurveData
  rw [dite_eq_left st]
  intro γ S h
  change actualCofiniteCurvePlanarSide (g := g) l (s X) (C X) γ = some S at h
  simp only [actualCofiniteCurvePlanarSide, originalReferencePlanarSide] at h
  split at h
  · next hp => exact hp.1
  · contradiction

end WP.V5.GenuineChildCut
