import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualAngularRotation
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinEdgeParameter
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonVertexSector

/-! The actual angular rotation retains both the common vertex sheet
and each original incident dart's exact geodesic lift and affine edge
parameter. The marked graph floor and every physical ray stay fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- The marked star in one actual covering sheet, including each literal
oriented edge parameter in that sheet. -/
def ParametrizedVertexAngles {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (p : OrbitSurface Γ)
    (angle : DartAt N p → ℝ) : Prop :=
  ∃ (z : ℍ) (r δ : ℝ) (b : DartAt N p → ℝ → ℍ),
    OrbitSurface.projection Γ z = p ∧ 0 < r ∧ 0 < δ ∧ r ≤ δ ∧
    (∀ e, δ ≤ (N.finish e - N.start e) / 2) ∧
    InjOn (OrbitSurface.projection Γ) (ball z r) ∧
    (∀ d, Isometry (b d) ∧ b d 0 = z ∧
      ∀ t, OrbitSurface.projection Γ (b d t) = N.curve d.val.1 (dartTravel N d.val t)) ∧
    klein '' ((OrbitSurface.projection Γ ⁻¹' N.support) ∩ ball z r) =
      (⋃ d, segment ℝ (klein z) (klein (b d δ))) ∩ (klein '' ball z r) ∧
    ∀ d, angle d = Complex.arg (klein (b d δ) - klein z)

/-- Entire actual angular rotation with each ray's true incident geodesic
parametrization retained. -/
theorem exists_parametrized_actual_angular_rotation {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N) :
    ∃ (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (h : ∀ p, Injective (angle p)),
      (∀ p ∈ N.vertices, ParametrizedVertexAngles N p (angle p)) ∧
      ∃ R : NetworkRotation N, R = networkAngularRotation N angle h := by
  classical
  have hVertex (p : OrbitSurface Γ) (d : DartAt N p) : p ∈ N.vertices := by
    rw [←d.property]
    obtain ⟨e,b⟩ := d.val
    cases b
    · exact N.start_vertex e
    · exact N.finish_vertex e
  have hAngles (p : OrbitSurface Γ) :
      ∃ a : DartAt N p → ℝ, Injective a ∧ (p ∈ N.vertices → ParametrizedVertexAngles N p a) := by
    by_cases hp : p ∈ N.vertices
    · obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective Γ p
      obtain ⟨r,hr,hπ,ep,hE,hI,hStar,δ,b,hδ,hR,hδe,hB⟩ :=
        exists_actual_vertex_klein_star_with_parametrizations N hN p hp z hz
      let a (d : DartAt N p) := Complex.arg (ep d - klein z)
      let dir (d : DartAt N p) := ‖ep d - klein z‖⁻¹ • (ep d - klein z)
      have hPos (d : DartAt N p) : 0 < ‖ep d - klein z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hE d))
      have hNorm (d : DartAt N p) : ‖dir d‖ = 1 := by
        dsimp only [dir]
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hPos d).le),
          inv_mul_cancel₀ (hPos d).ne']
      have hArg (d : DartAt N p) : Complex.arg (dir d) = a d := by
        dsimp only [dir,a]
        rw [Algebra.smul_def]
        exact Complex.arg_real_mul _ (inv_pos.mpr (hPos d))
      have ha : Injective a := by
        intro x y he
        apply hI
        exact Complex.ext_norm_arg ((hNorm x).trans (hNorm y).symm)
          ((hArg x).trans (he.trans (hArg y).symm))
      have hEp : ep = fun d => klein (b d δ) := funext fun d => (hB d).2.2.1
      refine ⟨a,ha,fun _ => ⟨z,r,δ,b,hz,hr,hδ,hR,hδe,hπ,?_,?_,?_⟩⟩
      · exact fun d => ⟨(hB d).1,(hB d).2.1,(hB d).2.2.2⟩
      · simpa only [hEp] using hStar
      · intro d
        change Complex.arg (ep d - klein z) = _
        rw [congrFun hEp d]
    · exact ⟨fun _ => 0,fun d _ _ => False.elim (hp (hVertex p d)),fun h => False.elim (hp h)⟩
  choose angle hAngle hStar using hAngles
  exact ⟨angle,hAngle,hStar,networkAngularRotation N angle hAngle,rfl⟩

/-- The angle's originally witnessed dart ray, expressed with the exact
wide-edge affine longitudinal coordinate. -/
theorem actual_parametrized_vertex_ray {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (p : OrbitSurface Γ)
    (angle : DartAt N p → ℝ) (hAngle : ParametrizedVertexAngles N p angle) :
    ∃ (z : ℍ) (r δ : ℝ) (b : DartAt N p → ℝ → ℍ) (E : DartAt N p → Icc (0 : ℝ) δ ≃ₜ I),
      OrbitSurface.projection Γ z = p ∧ 0 < r ∧ 0 < δ ∧ r ≤ δ ∧
      (∀ e, δ ≤ (N.finish e - N.start e) / 2) ∧
      InjOn (OrbitSurface.projection Γ) (ball z r) ∧
      (∀ d, Isometry (b d) ∧ b d 0 = z ∧
        ∀ t, OrbitSurface.projection Γ (b d t) = N.curve d.val.1 (dartTravel N d.val t)) ∧
      klein '' ((OrbitSurface.projection Γ ⁻¹' N.support) ∩ ball z r) =
        (⋃ d, segment ℝ (klein z) (klein (b d δ))) ∩ (klein '' ball z r) ∧
      ∀ d t, klein (b d t.val) = klein z +
        ((E d t).val * ‖klein (b d δ) - klein z‖) • unitRay (angle d) := by
  obtain ⟨z,r,δ,b,hz,hr,hδ,hR,hδe,hπ,hB,hStar,hA⟩ := hAngle
  choose E hE hE0 hE1 using fun d => exists_actual_klein_edge_parameter (b d) (hB d).1 0 δ hδ
  refine ⟨z,r,δ,b,E,hz,hr,hδ,hR,hδe,hπ,hB,hStar,?_⟩
  intro d t
  rw [hE d t,(hB d).2.1,hA]
  have h : ‖klein (b d δ) - klein z‖ • unitRay (Complex.arg (klein (b d δ) - klein z)) =
      klein (b d δ) - klein z := by
    rw [unitRay,Complex.real_smul,Complex.norm_mul_exp_arg_mul_I]
  rw [←smul_smul,h]

end WP.V5.Stage1.GeodesicNeighborhood
