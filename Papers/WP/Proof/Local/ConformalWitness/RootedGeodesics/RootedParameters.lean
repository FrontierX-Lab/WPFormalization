import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.FramedAxes

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.RootedGeodesics

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking
open WP.V5.Local.ConformalWitness.IntersectionCandidate

/-- Exact equivalence of WHOLE actual projected fibers before and after the
same frame; native metrics are used only to reuse the already actual maps. -/
theorem framed_axis_parameters_iff (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] (h : PSL2) (d e : l.group)
    (u v : PrimitiveAxis (DeckGroup l.group) univ) (s t x y : ℝ) :
    projection (reframedSurface Gamma h) (framedAxis Gamma l h d u s x) =
        projection (reframedSurface Gamma h) (framedAxis Gamma l h e v t y) ↔
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (u.axis (s + x)) =
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (v.axis (t + y)) := by
  let := nativeMetric Gamma
  let := nativeMetric (reframedSurface Gamma h)
  rw [framedAxis_projection, framedAxis_projection]
  exact (nativeReframe Gamma h).injective.eq_iff.trans
    (nativeLiftIsometry Gamma l).injective.eq_iff

/-- The selected actual crossing is moved to I. Complete self/cross real
parameter fibers hold for these SAME original axes and primitive periods. -/
theorem exists_rooted_geodesic_parameters (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (u v : PrimitiveAxis (DeckGroup l.group) univ)
    (hu : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u).Simple)
    (hv : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v).Simple)
    (hc : SingleCrossing (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u)
      (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v)) :
    ∃ (s t : ℝ) (delta : l.group),
      let h := modelFrame (u.axis s, 0)
      let c := framedAxis Gamma l h 1 u s
      let d := framedAxis Gamma l h delta⁻¹ v t
      c 0 = UpperHalfPlane.I ∧ d 0 = UpperHalfPlane.I ∧
      Isometry c ∧ Isometry d ∧
      framedDeck Gamma l h 1 u ∈ (reframedSurface Gamma h).val.group ∧
      framedDeck Gamma l h delta⁻¹ v ∈ (reframedSurface Gamma h).val.group ∧
      (∀ r : ℝ, framedDeck Gamma l h 1 u • c r = c (r + u.period)) ∧
      (∀ r : ℝ, framedDeck Gamma l h delta⁻¹ v • d r = d (r + v.period)) ∧
      (∀ x y : ℝ, x ∈ Icc 0 u.period → y ∈ Icc 0 u.period →
        projection (reframedSurface Gamma h) (c x) = projection (reframedSurface Gamma h) (c y) →
        x = y ∨ (x = 0 ∧ y = u.period) ∨ (x = u.period ∧ y = 0)) ∧
      (∀ x y : ℝ, x ∈ Icc 0 v.period → y ∈ Icc 0 v.period →
        projection (reframedSurface Gamma h) (d x) = projection (reframedSurface Gamma h) (d y) →
        x = y ∨ (x = 0 ∧ y = v.period) ∨ (x = v.period ∧ y = 0)) ∧
      (∀ x y : ℝ, x ∈ Icc 0 u.period → y ∈ Icc 0 v.period →
        projection (reframedSurface Gamma h) (c x) = projection (reframedSurface Gamma h) (d y) →
        (x = 0 ∨ x = u.period) ∧ (y = 0 ∨ y = v.period)) := by
  obtain ⟨s, t, delta, _, hzero, hselfu, hselfv, hcross⟩ :=
    primitive_crossing_aligned_parameters l.group u v hu hv hc
  let h := modelFrame (u.axis s, 0)
  have hh : h • UpperHalfPlane.I = u.axis s := modelFrame_smul_I _
  refine ⟨s, t, delta, ?_, ?_, framedAxis_isometry Gamma l h 1 u s,
    framedAxis_isometry Gamma l h delta⁻¹ v t,
    framedDeck_mem Gamma l h 1 u, framedDeck_mem Gamma l h delta⁻¹ v,
    framedAxis_translate Gamma l h 1 u s,
    framedAxis_translate Gamma l h delta⁻¹ v t, ?_, ?_, ?_⟩
  · change h⁻¹ • ((1 : l.group) • u.axis (s + 0)) = UpperHalfPlane.I
    rw [one_smul, add_zero, ← hh, inv_smul_smul]
  · change h⁻¹ • ((delta⁻¹ : l.group) • v.axis (t + 0)) = UpperHalfPlane.I
    rw [add_zero, ← hzero, ← hh, inv_smul_smul]
  · intro x y hx hy he
    exact hselfu x y hx hy ((framed_axis_parameters_iff Gamma l h 1 1 u u s s x y).mp he)
  · intro x y hx hy he
    apply hselfv x y hx hy
    simpa only [WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul] using
      (framed_axis_parameters_iff Gamma l h delta⁻¹ delta⁻¹ v v t t x y).mp he
  · intro x y hx hy he
    apply hcross x y hx hy
    simpa only [WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul] using
      (framed_axis_parameters_iff Gamma l h 1 delta⁻¹ u v s t x y).mp he

end WP.V5.Local.ConformalWitness.RootedGeodesics
