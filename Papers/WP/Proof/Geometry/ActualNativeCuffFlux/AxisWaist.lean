import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CuffFlux
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open PrimitiveAxisBridge WP.External.HyperbolicPacking

/-- The actual canonical hyperbolic axis is exactly the genuine coordinate
waist, including the longitudinal parameter rather than just its range. -/
theorem coordinates_actual_hyperbolicAxis (g : SL(2,ℝ)) (hg : 2 < |Matrix.trace g.val|) (t : ℝ) :
    coordinates g hg (hyperbolicAxis g hg t) = (0,t) := by
  change planeCoordinates ((conjugator g hg)⁻¹ • (conjugator g hg • axis t)) = _
  rw [inv_smul_smul]
  apply Prod.ext
  · change (axis t).re / (axis t).im = 0
    simp [axis]
  · change Real.log (axis t).im = t
    simp [axis]

/-- Any TRUE positive-period isometric axis has this exact coordinate
curve and derivative; the origin shift is actually derived by axis
uniqueness, not assumed as a metric dictionary. -/
theorem actual_axis_coordinate_curve (g : SL(2,ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (ht : ∀ t, g • a t = a (t+P)) :
    ∃ s : ℝ, (∀ t, coordinates g hg (a t) = (0,t+s)) ∧
      ∀ t, HasDerivAt (fun r : ℝ => coordinates g hg (a r)) (0,1) t := by
  obtain ⟨s,hs⟩ := axis_eq_shift g hg a ha P hP ht
  have he (t : ℝ) : coordinates g hg (a t) = (0,t+s) := by
    rw [hs t,coordinates_actual_hyperbolicAxis]
  refine ⟨s,he,?_⟩
  have hefun : (fun r : ℝ => coordinates g hg (a r)) = (fun r : ℝ => (0,r+s)) := funext he
  rw [hefun]
  intro t
  exact (hasDerivAt_const t (0:ℝ)).prodMk ((hasDerivAt_id t).add_const s)

/-- The same ORIGINAL raw primitive, translated by ONE original deck,
remains the actual positive-period axis for the conjugated generator. -/
theorem represented_conjugate_axis_waist (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : PrimitiveAxis (DeckGroup Γ) univ) (b : Γ) :
    let δ := (deckEquiv Γ).symm u.deck
    let g := ((b * δ * b⁻¹ : Γ) : SL(2,ℝ))
    ∃ hg : 2 < |Matrix.trace g.val|, ∃ s : ℝ,
      (∀ t, coordinates g hg ((b : SL(2,ℝ)) • u.axis t) = (0,t+s)) ∧
      ∀ t, HasDerivAt (fun r : ℝ => coordinates g hg ((b : SL(2,ℝ)) • u.axis r)) (0,1) t := by
  let δ := (deckEquiv Γ).symm u.deck
  let g := ((b * δ * b⁻¹ : Γ) : SL(2,ℝ))
  have hdeck : u.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have htrans (t : ℝ) : (δ : SL(2,ℝ)) • u.axis t = u.axis (t+u.period) := by
    have h := u.translates t
    rw [hdeck,deckEquiv_apply] at h
    exact h
  have ha : Isometry (fun t : ℝ => (b : SL(2,ℝ)) • u.axis t) :=
    (isometry_smul ℍ (b : SL(2,ℝ))).comp u.isometry
  have ht (t : ℝ) : g • ((b : SL(2,ℝ)) • u.axis t) = (b : SL(2,ℝ)) • u.axis (t+u.period) := by
    change ((b : SL(2,ℝ)) * (δ : SL(2,ℝ)) * (b : SL(2,ℝ))⁻¹) • ((b : SL(2,ℝ)) • u.axis t) = _
    simp only [mul_smul,inv_smul_smul,htrans]
  have hg := AxisClassification.hyperbolic_of_positive_axis g _ ha u.period u.period_pos ht
  exact ⟨hg,actual_axis_coordinate_curve g hg _ ha u.period u.period_pos ht⟩

end WP.V5.Stage1.CuffFlux
