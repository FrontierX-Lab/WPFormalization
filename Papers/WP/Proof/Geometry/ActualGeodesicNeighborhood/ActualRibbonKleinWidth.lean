import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdgeContinuousRails

/-! A finite collection of actual edge strips has a uniform positive
radial width within the original open Klein disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Metric
open scoped unitInterval UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- A finite family's closed zero edges lie in the open Klein disk, so
the same remains true for one common two-sided radial width. -/
theorem exists_uniform_klein_ribbon_width {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [Finite D] (F : D → C(ℝ × ℝ,ℂ))
    (hZero : ∀ (d : D) (s : I), ‖F d (s.val,0)‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (d : D) (s : I) (r : ℝ), |r| < ε → ‖F d (s.val,r)‖ < 1 := by
  let W : C((D × I) × ℝ, ℂ) :=
    ⟨fun p => F p.1.1 (p.1.2.val,p.2),by
      let M : D × (I × ℝ) → ℂ := fun p => F p.1 (p.2.1.val,p.2.2)
      have hM : Continuous M := continuous_prod_of_discrete_left.mpr fun d =>
        (F d).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      exact hM.comp (Homeomorph.prodAssoc _ _ _).continuous⟩
  let U : Set ((D × I) × ℝ) := W ⁻¹' ball (0 : ℂ) 1
  have hU : IsOpen U := isOpen_ball.preimage W.continuous
  have hK : IsCompact (univ : Set (D × I)) := isCompact_univ
  have hSub : (univ : Set (D × I)) ×ˢ {(0 : ℝ)} ⊆ U := by
    rintro ⟨⟨d,s⟩,r⟩ ⟨_,hr⟩
    have hr' : r = 0 := hr
    subst r
    exact mem_ball_zero_iff.mpr (hZero d s)
  obtain ⟨P,V,_,hV,hP,h₀,hPV⟩ := generalized_tube_lemma hK isCompact_singleton hU hSub
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₀ (mem_singleton (0 : ℝ))))
  refine ⟨ε,hε,?_⟩
  intro d s r hr
  have hrV : r ∈ V := hεV (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hr)
  have hh : ((d,s),r) ∈ U := hPV ⟨hP (mem_univ (d,s)),hrV⟩
  change F d (s.val,r) ∈ ball (0 : ℂ) 1 at hh
  exact mem_ball_zero_iff.mp hh

/-- Restrict an actual lifted strip to the safe Klein disk, then project
to the original quotient. The resulting strip is continuous on the whole rectangle. -/
def projectedKleinRail {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : C(ℝ × ℝ,ℂ)) (s : I ≃ₜ I) (r : C(I,ℝ))
    (hF : ∀ p : I × I, ‖F ((s p.1).val,r p.2)‖ < 1) :
    C(I × I,OrbitSurface Γ) :=
  let G : C(I × I, ball (0 : ℂ) 1) :=
    ⟨fun p => ⟨F ((s p.1).val,r p.2),mem_ball_zero_iff.mpr (hF p)⟩,
      (F.continuous.comp
        (((continuous_subtype_val.comp s.continuous).comp continuous_fst).prodMk
          (r.continuous.comp continuous_snd))).subtype_mk _⟩
  ⟨fun p => OrbitSurface.projection Γ (kleinHomeomorph.symm (G p)),
    (OrbitSurface.continuous_projection Γ).comp (kleinHomeomorph.symm.continuous.comp G.continuous)⟩

theorem projectedKleinRail_eq_projection {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (F : C(ℝ × ℝ,ℂ)) (s : I ≃ₜ I) (r : C(I,ℝ))
    (hF : ∀ p : I × I, ‖F ((s p.1).val,r p.2)‖ < 1)
    (p : I × I) (z : ℍ) (hz : F ((s p.1).val,r p.2) = klein z) :
    projectedKleinRail (Γ := Γ) F s r hF p = OrbitSurface.projection Γ z := by
  apply congrArg (OrbitSurface.projection Γ)
  apply klein_injective
  exact (congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)).trans hz

end WP.V5.Stage1.GeodesicNeighborhood
