import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPolygonDiskRadial

/-! The actual benchmark disk's radial homotopy is jointly continuous
away from its center. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open Set Metric _root_.Topology

/-- The genuine radial map is continuous on its literal punctured domain. -/
theorem actualPolygonDiskRadial_continuousOn :
    ContinuousOn (fun u : unitInterval × Complex.ClosedUnitDisc =>
      actualPolygonDiskRadial u.1 u.2) {u | u.2.val ≠ 0} := by
  let S : Set (unitInterval × Complex.ClosedUnitDisc) := {u | u.2.val ≠ 0}
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun u : S => (actualPolygonDiskRadial u.val.1 u.val.2).val)
  let T (u : S) : ℝ := (u.val.1 : ℝ)
  let Z (u : S) : ℂ := u.val.2.val
  have hT : Continuous T :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hZ : Continuous Z :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hNZ (u : S) : Z u ≠ 0 := u.property
  have hFormula : (fun u : S => (actualPolygonDiskRadial u.val.1 u.val.2).val) =
      (fun u : S => ((1 - T u) + T u / ‖Z u‖) • Z u) := by
    funext u
    rw [actualPolygonDiskRadial, dite_eq_right (hNZ u)]
  rw [hFormula]
  exact ((continuous_const.sub hT).add (hT.div hZ.norm
    (fun u => norm_ne_zero_iff.mpr (hNZ u)))).smul hZ

end WP.Topology.CanonicalOrientableEuler
