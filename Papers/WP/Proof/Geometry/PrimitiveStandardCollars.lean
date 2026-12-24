import Papers.WP.Proof.Geometry.AmbientDisjointCollars
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Metric MeasureTheory
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel Axial Classification PrimitiveAxisBridge FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual once-traversed geodesic loop is simple whenever its original
unoriented free homotopy class has a simple representative. -/
theorem primitiveLoop_simple_of_simple_representative
    (u : PrimitiveAxis (DeckGroup Γ) univ) (f : ClosedLoop (OrbitSurface Γ))
    (hf : f.Simple) (huf : (primitiveLoop Γ u).UnorientedFreelyHomotopic f) :
    (primitiveLoop Γ u).Simple := by
  have hi := primitiveAxis_simple_representative Γ u f hf huf
  intro s hs t ht he
  have hs' : (s : ℝ) * u.period ∈ Ico 0 u.period := by
    change (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < 1 at hs
    exact ⟨mul_nonneg hs.1 u.period_pos.le,
      by simpa only [one_mul] using mul_lt_mul_of_pos_right hs.2 u.period_pos⟩
  have ht' : (t : ℝ) * u.period ∈ Ico 0 u.period := by
    change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 1 at ht
    exact ⟨mul_nonneg ht.1 u.period_pos.le,
      by simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 u.period_pos⟩
  have he' : (OrbitSurface.projection Γ ∘ u.axis) ((s : ℝ) * u.period) =
      (OrbitSurface.projection Γ ∘ u.axis) ((t : ℝ) * u.period) := he
  exact Subtype.ext (mul_right_cancel₀ u.period_pos.ne' (hi hs' ht' he'))

/-- Exact standard collar area for an arbitrary actual primitive axis.
Neither hyperbolicity nor a choice of canonical axis is an input. -/
theorem primitiveAxis_standard_collar_area
    (u : PrimitiveAxis (DeckGroup Γ) univ) (hu : (primitiveLoop Γ u).Simple) :
    OrbitSurface.area Γ
      {p | infDist p (OrbitSurface.projection Γ '' range u.axis) <
        Real.arsinh (1 / Real.sinh (u.period / 2))} =
      ENNReal.ofReal (2 * u.period / Real.sinh (u.period / 2)) := by
  let γ : Γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hdeck
  rw [representedAxis_projected_trace_eq Γ u γ hγ hdeck,
    representedAxis_period_eq Γ u γ hdeck]
  exact area_simple_lift_standard_collar Γ (primitiveLoop Γ u) hu (primitiveLift Γ u)
    (fun _ => rfl) γ (primitiveLift_endpoints Γ u) hγ

/-- Actual primitive axes with simple projected loops and disjoint traces
have disjoint standard collars, with their original periods and traces. -/
theorem primitiveAxis_standard_collars_disjoint
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : (primitiveLoop Γ u).Simple) (hv : (primitiveLoop Γ v).Simple)
    (hd : Disjoint (OrbitSurface.projection Γ '' range u.axis)
      (OrbitSurface.projection Γ '' range v.axis)) :
    Disjoint
      {p | infDist p (OrbitSurface.projection Γ '' range u.axis) <
        Real.arsinh (1 / Real.sinh (u.period / 2))}
      {p | infDist p (OrbitSurface.projection Γ '' range v.axis) <
        Real.arsinh (1 / Real.sinh (v.period / 2))} := by
  let γ : Γ := (deckEquiv Γ).symm u.deck
  let δ : Γ := (deckEquiv Γ).symm v.deck
  have hdeckγ : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdeckδ : v.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hdeckγ
  have hδ := representedAxis_hyperbolic Γ v δ hdeckδ
  have htraceγ := representedAxis_projected_trace_eq Γ u γ hγ hdeckγ
  have htraceδ := representedAxis_projected_trace_eq Γ v δ hδ hdeckδ
  rw [htraceγ, htraceδ] at hd
  rw [htraceγ, htraceδ, representedAxis_period_eq Γ u γ hdeckγ,
    representedAxis_period_eq Γ v δ hdeckδ]
  exact simple_lifts_standard_collars_disjoint Γ (primitiveLoop Γ u) (primitiveLoop Γ v)
    hu hv (primitiveLift Γ u) (primitiveLift Γ v) (fun _ => rfl) (fun _ => rfl)
    γ δ (primitiveLift_endpoints Γ u) (primitiveLift_endpoints Γ v) hγ hδ hd

/-- The exact actual unoriented primitive-class trace and length are used;
only an original simple free representative is required for its area. -/
theorem primitiveClass_standard_collar_area_of_simple_representative
    (c : Classes.Primitive Γ) (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (hcf : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f) :
    OrbitSurface.area Γ
      {p | infDist p (Classes.trace Γ c) <
        Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))} =
      ENNReal.ofReal (2 * Classes.length Γ c / Real.sinh (Classes.length Γ c / 2)) :=
  primitiveAxis_standard_collar_area Γ (Classes.representative Γ c)
    (primitiveLoop_simple_of_simple_representative Γ _ f hf hcf)

/-- Distinct actual unoriented primitive classes with disjoint original
simple representatives have disjoint standard ambient collars. The
geodesic traces are proved disjoint, not postulated as a new field. -/
theorem primitiveClass_standard_collars_disjoint_of_representatives
    (c d : Classes.Primitive Γ) (hne : c ≠ d)
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hcf : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f)
    (hdg : (primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic g)
    (hd : Disjoint f.trace g.trace) :
    Disjoint
      {p | infDist p (Classes.trace Γ c) <
        Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))}
      {p | infDist p (Classes.trace Γ d) <
        Real.arsinh (1 / Real.sinh (Classes.length Γ d / 2))} :=
  primitiveAxis_standard_collars_disjoint Γ (Classes.representative Γ c)
    (Classes.representative Γ d)
    (primitiveLoop_simple_of_simple_representative Γ _ f hf hcf)
    (primitiveLoop_simple_of_simple_representative Γ _ g hg hdg)
    (primitiveClass_traces_disjoint_of_ne Γ c d hne f g hf hg hcf hdg hd)

end WP.Geometry.HyperbolicCollar
