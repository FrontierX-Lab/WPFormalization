import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.VertexRailModel
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinExtendedDartRay

/-! Under the common edge parameter, the signed radial differential has
the exact original transverse direction of the actual vertex rail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.EuclideanConvexFan

/-- The original real outgoing-ray coordinate is smooth everywhere. -/
theorem kleinRayCoordinate_contDiff (o : ℂ) (a : ℝ) :
    ContDiff ℝ 1 (kleinRayCoordinate o a) := by
  unfold kleinRayCoordinate
  simp only [←Complex.reCLM_apply]
  exact Complex.reCLM.contDiff.comp
    (contDiff_id.sub contDiff_const |>.div_const (unitRay a))

/-- Reparameterizing the longitudinal variable leaves the signed radial
differential equal to the original radial differential times its sign. -/
theorem exists_signed_vertex_rail_strict_differential {n : ℕ} {a : Fin n → ℝ}
    (M : VertexRailModel a) (i : Fin n) (b right : Bool) (o : ℂ)
    (f : ℝ → ℝ) (s f' : ℝ) (hf : HasStrictDerivAt f f' s) (hs : 0 < f s) :
    ∃ (DL : (ℝ × ℝ) →L[ℝ] ℂ) (u : ℂ),
      HasStrictFDerivAt (fun p : ℝ × ℝ => o + M.rail i b (f p.1,(if right then p.2 else -p.2)))
        DL (s,0) ∧
      DL (0,1) = (if right then 1 else -1 : ℝ) • u ∧
      0 < (if b then 1 else -1 : ℝ) * cross (unitRay (a i)) u := by
  obtain ⟨DM,hM,hTM⟩ := M.radial i b (f s) hs
  let k := (if right then 1 else -1 : ℝ)
  have hRad (r : ℝ) : (if right then r else -r) = k * r := by cases right <;> simp [k]
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A := ((ContinuousLinearMap.toSpanSingleton ℝ f').comp P).prod (k • Q)
  have hLong := hf.hasStrictFDerivAt.comp (s,0) P.hasStrictFDerivAt
  have hRadial : HasStrictFDerivAt (fun p : ℝ × ℝ => (if right then p.2 else -p.2))
      (k • Q) (s,0) := by
    have he : (fun p : ℝ × ℝ => (if right then p.2 else -p.2)) = fun p => k • Q p :=
      funext fun p => hRad p.2
    rw [he]
    exact Q.hasStrictFDerivAt.const_smul k
  have hIn := hLong.prodMk hRadial
  have hFloor : (f ((s,0) : ℝ × ℝ).1,(if right then ((s,0) : ℝ × ℝ).2 else -((s,0) : ℝ × ℝ).2)) = (f s,0) := by
    rw [hRad,mul_zero]
  rw [←hFloor] at hM
  have hD := (hM.comp (s,0) hIn).const_add o
  refine ⟨DM.comp A,DM (0,1),hD,?_,hTM⟩
  have hA : A (0,1) = k • ((0,1) : ℝ × ℝ) := by simp [A,P,Q]
  rw [ContinuousLinearMap.comp_apply,hA,map_smul]

/-- The two chosen sign conventions give positive transversality in the
outgoing terminal chart and negative transversality in the initial chart. -/
theorem signed_vertex_rail_transverse (right : Bool) (a : ℝ) (u : ℂ)
    (hR : 0 < (if right then 1 else -1 : ℝ) * cross (unitRay a) u) :
    0 < cross (unitRay a) ((if right then 1 else -1 : ℝ) • u) := by
  rw [cross_smul_right]
  exact hR

theorem signed_initial_vertex_rail_transverse (right : Bool) (a : ℝ) (u : ℂ)
    (hR : 0 < (if !right then 1 else -1 : ℝ) * cross (unitRay a) u) :
    cross (unitRay a) ((if right then 1 else -1 : ℝ) • u) < 0 := by
  rw [cross_smul_right]
  cases right <;> dsimp at * <;> linarith

end WP.V5.Stage1.GeodesicNeighborhood
