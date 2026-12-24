import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinFaceClassification
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasCompleteness

/-! The null ideal poles of the intrinsic origin roof are literal
retained labels of the actual cofinite surface's own cusp atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount

/-- The original complete labelled cusp atlas supplies the exact
label and deck translate of an actual primitive parabolic pole. -/
theorem actual_primitive_klein_pole_eq_labelled_cusp {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (g : C.lift.group)
    (hg : g ∈ primitiveParabolics C.lift.group) (Q : SL(2, ℝ)) (d : ℝ) (hd : d ≠ 0)
    (hQ : inFrame Q g = unipotent d ∨ inFrame Q g = -unipotent d) :
    ∃ (j : Fin n) (e : C.lift.group),
      let P := C.atlas.scaling (C.labels j)
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I =
        originKleinPole (P⁻¹ * ((e⁻¹ : C.lift.group) : SL(2, ℝ))) := by
  let Δ := C.lift.group
  let _: DiscreteTopology Δ := C.discrete
  let _: IsCancelSMul Δ ℍ := C.free
  let κ : ParabolicCuspClass Δ := Quotient.mk (parabolicCuspSetoid Δ) ⟨g,hg⟩
  obtain ⟨k,hκ⟩ := cuspClass_surjective Δ C.atlas κ
  let j := C.labels.symm k
  let P := C.atlas.scaling k
  let a := C.atlas.generator k
  have ha := atlas_generator_primitive Δ C.atlas k
  have hA := atlas_generator_signed_frame Δ C.atlas k
  have hκ' : (Quotient.mk (parabolicCuspSetoid Δ) ⟨a,ha⟩ : ParabolicCuspClass Δ) =
      Quotient.mk (parabolicCuspSetoid Δ) ⟨g,hg⟩ := hκ
  obtain ⟨e,he⟩ :=
    (primitive_cuspClass_eq_iff_pole_orbit Δ a g ha hg P Q 1 d one_ne_zero hd hA hQ).mp hκ'
  refine ⟨j,e,?_⟩
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I =
    originKleinPole ((C.atlas.scaling (C.labels j))⁻¹ * ((e⁻¹ : Δ) : SL(2, ℝ)))
  rw [show C.labels j = k from C.labels.apply_symm_apply k]
  change _ = originKleinPole (P⁻¹ * ((e⁻¹ : Δ) : SL(2, ℝ)))
  rw [Subgroup.coe_inv,originKleinPole_precompose,originKleinPole_eq_actual_ideal_point P⁻¹,inv_inv]
  exact he.symm

/-- A finite point of the actual labelled cofinite source belongs to
the intrinsic origin contact hull. Its support is either finite with
finitely many origin contacts or centered at an exact retained label. -/
theorem actual_labelled_cusp_origin_envelope_face_cover {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i : Fin n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤) (q : ℂ) (hq : ‖q‖ < 1) :
    let P := S.atlas.scaling (S.labels i)
    let W := originKleinBoundaryWeight S.lift.group P
    ∃ a b c : ℝ,
      let X (u : ℂ) := a + b * u.re + c * u.im
      let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧
      X q = sInf (originKleinBoundaryMajorantValues W q) ∧
      q ∈ convexHull ℝ C ∧
      ((∃ (z : ℍ) (k : ℝ), 0 < k ∧ X = originKleinSupportPlane z k ∧ C.Finite) ∨
        ∃ (j : Fin n) (e : S.lift.group),
          let Q := S.atlas.scaling (S.labels j)
          let u := originKleinPole (Q⁻¹ * ((e⁻¹ : S.lift.group) : SL(2, ℝ)))
          j ≠ i ∧ X = fun v => a * (1 - (u * star v).re)) := by
  intro P W
  let Δ := S.lift.group
  let _: DiscreteTopology Δ := S.discrete
  let _: IsCancelSMul Δ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Δ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Δ S.atlas (S.labels i)
  obtain ⟨a,b,c,hSup,hInf,hHull,hKind⟩ :=
    actual_cofinite_origin_envelope_face_cover Δ hf P p hp hP q hq
  refine ⟨a,b,c,hSup,hInf,hHull,?_⟩
  rcases hKind with hFinite | ⟨g,Q,d,hg,hd,hQ,hZero,hX⟩
  · exact Or.inl hFinite
  · obtain ⟨j,e,he⟩ := actual_primitive_klein_pole_eq_labelled_cusp S g hg Q d hd hQ
    have hNe : j ≠ i := by
      intro hji
      subst j
      change W (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I) = 0 at hZero
      rw [he] at hZero
      change originKleinBoundaryWeight Δ P (originKleinPole (P⁻¹ * ((e⁻¹ : Δ) : SL(2, ℝ)))) = 0
        at hZero
      rw [originKleinBoundaryWeight_at_site Δ P p hp hP e] at hZero
      exact (originKleinDecoration_pos _).ne' hZero
    refine Or.inr ⟨j,e,hNe,?_⟩
    funext v
    rw [congrFun hX v,he]

end WP.V5.Brownian.BC
