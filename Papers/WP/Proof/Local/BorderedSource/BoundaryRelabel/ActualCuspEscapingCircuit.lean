import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.ActualRepresentative

/-! An original primitive parabolic deck element has literal orbit circuits
at arbitrary compact avoidance on its full actual quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.ConformalWitness.CuspEscape

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.ParabolicLoops

/-- The original frame and the actual horizontal period give a whole
upstairs path outside any prescribed compact set of the source quotient. -/
theorem actual_primitive_parabolic_escaping_circuit
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (d : Γ) (hd : d ∈ primitiveParabolics Γ)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ (x : ℍ) (p : Path x (d • x)), ∀ t, OrbitSurface.projection Γ (p t) ∉ K := by
  obtain ⟨P, δ, q, m, hq, hm, hFrame, hAct, _, _, hRoot, _⟩ :=
    exists_actual_parabolic_cusp_frame Γ d hd.1 hd.2.1
  have hOne : m = 1 := by
    by_contra h
    exact hd.2.2 δ m (by omega) hRoot.symm
  have he : δ = d := by simpa only [hOne, pow_one] using hRoot.symm
  subst δ
  have hAct' (z : ℍ) : (d : SL(2, ℝ)) • (P • z) = P • (unipotent q • z) := by
    simpa only [unipotent_smul] using hAct z
  obtain ⟨Y, _, _, _, hDis, _, _⟩ :=
    high_horizontal_circle_avoids_compact Γ d hd P q hq hFrame hAct' K hK
  let g := framedHorizontal P q (Real.exp Y) (Real.exp_pos _)
  let p : Path (g 0) (d • g 0) :=
    ⟨g, rfl, framedHorizontal_endpoint Γ d P q _ _ hAct'⟩
  exact ⟨g 0, p, fun t h => disjoint_left.mp hDis h ⟨t, rfl⟩⟩

end WP.V5.Local.ConformalWitness.CuspEscape
