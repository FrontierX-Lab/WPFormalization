import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.SimplePrimitive
import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation

/-! Actual whole-parameter horizontal representatives of the ORIGINAL simple
parabolic free class, with the original monodromy and primitive generator. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ParabolicLoops

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry

/-- The actual framed horizontal segment on the original upper half plane. -/
def framedHorizontal (P : SL(2, ℝ)) (q y : ℝ) (hy : 0 < y) : C(unitInterval, ℍ) :=
  ⟨fun t => P • ParabolicDeformation.horizontal q y hy (t : ℝ),
    (isometry_smul ℍ P).continuous.comp
      ((ParabolicDeformation.horizontal_lipschitz q y hy).continuous.comp continuous_subtype_val)⟩

theorem framedHorizontal_endpoint (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q y : ℝ) (hy : 0 < y)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z)) :
    framedHorizontal P q y hy 1 = (gamma : SL(2, ℝ)) • framedHorizontal P q y hy 0 := by
  change P • ParabolicDeformation.horizontal q y hy 1 =
    (gamma : SL(2, ℝ)) • (P • ParabolicDeformation.horizontal q y hy 0)
  rw [ParabolicDeformation.horizontal_endpoints, hact]

/-- The original quotient projection, not a new curve in an abstract cylinder. -/
def horizontalLoop (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (y : ℝ) (hy : 0 < y) : ClosedLoop (OrbitSurface Gamma) :=
  SubgroupLoops.projectedLoop Gamma (framedHorizontal P q y hy) gamma
    (framedHorizontal_endpoint Gamma gamma P q y hy hact)

@[simp] theorem horizontalLoop_parameter (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (y : ℝ) (hy : 0 < y) (t : unitInterval) :
    (horizontalLoop Gamma gamma P q hact y hy).map t =
      OrbitSurface.projection Gamma (P • ParabolicDeformation.horizontal q y hy (t : ℝ)) := rfl

/-- The actual upstairs deformation descends with matching endpoints at EVERY
homotopy time, preserving the original free-homotopy relation verbatim. -/
theorem freelyHomotopic_horizontalLoop (Gamma : Subgroup SL(2, ℝ))
    (f : ClosedLoop (OrbitSurface Gamma)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Gamma ∘ F = f.map) (gamma : Gamma)
    (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (P : SL(2, ℝ)) (q : ℝ)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (y : ℝ) (hy : 0 < y) :
    f.FreelyHomotopic (horizontalLoop Gamma gamma P q hact y hy) := by
  refine ⟨{
    toFun := fun p => OrbitSurface.projection Gamma (ParabolicDeformation.deformation P q y F p)
    continuous_toFun := (OrbitSurface.continuous_projection Gamma).comp
      (ParabolicDeformation.deformation P q y F).continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro t
    rw [ParabolicDeformation.deformation_zero]
    exact congrFun hF t
  · intro t
    rw [ParabolicDeformation.deformation_one _ _ _ hy]
    rfl
  · intro r
    change OrbitSurface.projection Gamma (ParabolicDeformation.deformation P q y F (r, 0)) =
      OrbitSurface.projection Gamma (ParabolicDeformation.deformation P q y F (r, 1))
    rw [ParabolicDeformation.deformation_endpoints gamma P q y hact F hend]
    exact (OrbitSurface.projection_smul Gamma gamma _).symm

/-- The actual original simple parabolic class has its OWN primitive gamma,
frame and signed nonzero shift, and a true free homotopy to EVERY height.
Neither an end bounded by f nor a topological annulus is assumed or concluded. -/
theorem simple_parabolic_horizontal_representatives (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2) :
    (∀ eta : Gamma, ∀ m : ℕ, 2 ≤ m → eta ^ m ≠ gamma) ∧
    ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q) ∧
      ∃ hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z),
        ∀ (y : ℝ) (hy : 0 < y),
          f.FreelyHomotopic (horizontalLoop Gamma gamma P q hact y hy) := by
  have hprim := primitive_of_simple_parabolic_lift Gamma f hsimple F (congrFun hF)
    gamma hend hne hpar
  obtain ⟨P, delta, q, m, hq, hm, hform, hact, _, _, hroot, _⟩ :=
    exists_actual_parabolic_cusp_frame Gamma gamma hne hpar
  have hmone : m = 1 := by
    by_contra hn
    exact hprim delta m (by omega) hroot.symm
  have hdelta : delta = gamma := by simpa only [hmone, pow_one] using hroot.symm
  subst delta
  have hact' : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z) := by
    simpa only [unipotent_smul] using hact
  exact ⟨hprim, P, q, hq, hform, hact', fun y hy =>
    freelyHomotopic_horizontalLoop Gamma f F hF gamma hend P q hact' y hy⟩

end WP.V5.Local.ConformalWitness.ParabolicLoops
