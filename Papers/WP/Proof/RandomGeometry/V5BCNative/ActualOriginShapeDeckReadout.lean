import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientShapeReadouts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicShapeHolonomy

/-! The original relative geometry determines every actual marked deck
matrix by a finite countable word on the exact intrinsic dimension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n k : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

private theorem actual_origin_global_shape_rows :
    ∃ M : ℂ → SL(2, ℝ),
      (∀ u, ‖u‖ = 1 → originKleinPole (M u) = u) ∧
      ∀ u, (∃ (j : Fin n) (g : Γ), originKleinPole (actualOriginShapeCuspRow S i j g) = u) →
        ∃ (j : Fin n) (g : Γ), M u = actualOriginShapeCuspRow S i j g := by
  classical
  let C (u : ℂ) := ∃ (j : Fin n) (g : Γ), originKleinPole (actualOriginShapeCuspRow S i j g) = u
  have hP (u : ℂ) (hu : ‖u‖ = 1) : ∃ Q : SL(2, ℝ), originKleinPole Q = u := by
    obtain ⟨Q,hQ⟩ := actual_klein_ideal_frame_exists u hu
    exact ⟨Q⁻¹,by rw [originKleinPole_eq_actual_ideal_point,inv_inv,hQ]⟩
  let M (u : ℂ) := if h : C u then actualOriginShapeCuspRow S i h.choose h.choose_spec.choose
    else if h : ‖u‖ = 1 then (hP u h).choose else 1
  refine ⟨M,?_,?_⟩
  · intro u hu
    by_cases h : C u
    · dsimp only [M]
      rw [dite_eq_left h]
      exact h.choose_spec.choose_spec
    · dsimp only [M]
      rw [dite_eq_right h,dite_eq_left hu]
      exact (hP u hu).choose_spec
  · intro u h
    refine ⟨h.choose,h.choose_spec.choose,?_⟩
    dsimp only [M]
    rw [dite_eq_left h]

private theorem actual_origin_lifted_shape_readout (e : ActualOriginShapeParameterIndex S i ≃ Fin k)
    (M : ℂ → SL(2, ℝ)) (hP : ∀ u, ‖u‖ = 1 → originKleinPole (M u) = u)
    (hM : ∀ u, (∃ (j : Fin n) (g : Γ), originKleinPole (actualOriginShapeCuspRow S i j g) = u) →
      ∃ (j : Fin n) (g : Γ), M u = actualOriginShapeCuspRow S i j g) :
    ActualOriginIntrinsicTriangleReadout S i (actualOriginShapeCoordinates S i e) M := by
  intro t
  let x := actualOriginShapeCoordinates S i e
  obtain ⟨L,G,D,hD,hV,hLambda⟩ := actual_origin_quotient_shape_witness S i e t.1
  refine ⟨D,hD,?_⟩
  rintro a b ⟨a',rfl⟩ ⟨b',rfl⟩ hNe
  let F := actualOriginLiftedFanVertex S i t
  let A (a' : Fin 3) := actualOriginShapeCuspRow S i (L a') (t.2 * G a')
  have hA (a' : Fin 3) : originKleinPole (A a') = F a' := by
    dsimp only [A]
    rw [actual_origin_shape_cusp_row_deck,originKleinPole_precompose,hV]
    exact (actual_origin_lifted_fan_vertex_eq_deck S i t.1 t.2 a').symm
  have hEqu (a' : Fin 3) (N : SL(2, ℝ)) :
      actualOriginPhysicalLambda (M (F a')) N = actualOriginPhysicalLambda (A a') N := by
    obtain ⟨j,g,hJG⟩ := hM (F a') ⟨L a',t.2 * G a',hA a'⟩
    rw [hJG]
    apply actual_origin_shape_lambda_eq_of_shared_cusp
    rw [hA,←hJG]
    exact hP _ ((actual_origin_lifted_fan_vertex_geometry S i t).1 a')
  have hNe' : actualOriginQuotientFanVertex S i t.1 a' ≠ actualOriginQuotientFanVertex S i t.1 b' := by
    intro he
    apply hNe
    rw [actual_origin_lifted_fan_vertex_eq_deck,actual_origin_lifted_fan_vertex_eq_deck,he]
  obtain ⟨W,hW,hWLambda⟩ := hLambda a' b' hNe'
  refine ⟨W,hW,?_⟩
  change actualOriginPhysicalLambda (M (F a')) (M (F b')) = D * actualOriginIntrinsicEdge W x
  rw [hEqu a',actual_origin_physical_lambda_comm (A a'),hEqu b',
    actual_origin_physical_lambda_comm (A b')]
  simp only [A,actual_origin_shape_cusp_row_deck,actual_origin_physical_lambda_right_frame]
  exact hWLambda

/-- Every actual original deck transformation is read from a countable
shape word with the literal finite relative-angle and width coordinates. -/
theorem actual_origin_deck_holonomy_from_actual_shape
    (e : ActualOriginShapeParameterIndex S i ≃ Fin k)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    let x := actualOriginShapeCoordinates S i e
    ∃ Q : SL(2, ℝ), ∀ g : Γ, ∃ W : ActualOriginIntrinsicRouteCode k,
      (∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x) ∧
      let A := actualOriginIntrinsicRoute W x
      ((g : SL(2, ℝ)) = Q*A*Q⁻¹ ∨ (g : SL(2, ℝ)) = -(Q*A*Q⁻¹)) := by
  intro x
  let _ := S.discrete
  let _ := S.free
  obtain ⟨t,_,_,_⟩ := actual_origin_quotient_fan_closed_cover S i hf
    (OrbitSurface.projection Γ UpperHalfPlane.I)
  obtain ⟨M,hP,hM⟩ := actual_origin_global_shape_rows S i
  exact actual_origin_deck_eq_intrinsic_shape_word S i x M hP
    (actual_origin_lifted_shape_readout S i e M hP hM) hf t

end WP.V5.Brownian.BC
