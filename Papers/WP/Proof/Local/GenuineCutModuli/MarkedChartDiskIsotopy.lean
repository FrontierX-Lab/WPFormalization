import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SurfaceMarkedPointMotion
import Papers.WP.Proof.Topology.Clutching.PunctureAlexanderHomotopy

/-! A correction supported in an actual marked end chart is isotopic
relative to its center and every original point outside that chart disk. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Function Metric
open scoped unitInterval

namespace WP.Topology.RelativeHomeomorphGerm

open WP.Topology.SurfaceMarkedPointMotion WP.Topology.PunctureAlexander

/-- An arbitrary given actual compact chart correction fixing the center
has a jointly continuous supported isotopy, through homeomorphisms with
jointly continuous inverses. -/
theorem exists_marked_chart_disk_supported_isotopy {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : OpenPartialHomeomorph ℂ X) (R : ℝ) (hR : 0 < R)
    (hP : closedBall (0 : ℂ) R ⊆ p.source) (H : X ≃ₜ X)
    (hH : EqOn H id (p '' closedBall (0 : ℂ) R)ᶜ) (hCenter : H (p 0) = p 0) :
    ∃ J : I → X ≃ₜ X, J 0 = Homeomorph.refl X ∧ J 1 = H ∧
      Continuous (fun z : I × X => J z.1 z.2) ∧
      Continuous (fun z : I × X => (J z.1).symm z.2) ∧
      (∀ t, J t (p 0) = p 0) ∧
      ∀ t, EqOn (J t) id (p '' closedBall (0 : ℂ) R)ᶜ := by
  let D := closedBall (0 : ℂ) R
  let K := p '' D
  have hD : IsCompact D := isCompact_closedBall _ _
  have hK : IsCompact K := hD.image_of_continuousOn (p.continuousOn.mono hP)
  have hT : K ⊆ p.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact p.map_source (hP hz)
  obtain ⟨g,hg,hFormula⟩ := exists_compactly_supported_chart_homeomorph p H K hK hT hH
  have hImage : p.symm '' K = D := by
    change p.symm '' (p '' D) = D
    rw [image_image]
    have hEq : EqOn (fun z => p.symm (p z)) id D := fun _ hz => p.left_inv (hP hz)
    rw [hEq.image_eq,image_id]
  rw [hImage] at hg
  have h0 : 0 ∈ p.source := hP (mem_closedBall_self hR.le)
  have hg0 : g 0 = 0 := by rw [hFormula 0 h0,hCenter,p.left_inv h0]
  obtain ⟨f,hStart,hStop,hF,hFi,hF0,hFix⟩ := exists_puncture_disk_supported_isotopy g hg0 R hR hg
  obtain ⟨J,hJ,hJi,hJOut,hJFormula⟩ := exists_chart_supported_homeomorph_family p.symm
    f hF hFi D hD hP hFix
  have hJOut' (t : I) : EqOn (J t) id Kᶜ := hJOut t
  have hJFormula' (t : I) (x : X) (hx : x ∈ p.target) : J t x = p (f t (p.symm x)) :=
    hJFormula t x hx
  refine ⟨J,?_,?_,hJ,hJi,fun t => ?_,hJOut'⟩
  · apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ p.target
    · rw [hJFormula' 0 x hx,hStart]
      exact p.right_inv hx
    · exact hJOut' 0 (fun h => hx (hT h))
  · apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ p.target
    · have hy : H x ∈ p.target := by
        by_contra h
        have he : H (H x) = H x := hH (fun h' => h (hT h'))
        exact h ((H.injective he).symm ▸ hx)
      rw [hJFormula' 1 x hx,hStop,hFormula _ (p.map_target hx),p.right_inv hx,p.right_inv hy]
    · exact (hJOut' 1 (fun h => hx (hT h))).trans (hH (fun h => hx (hT h))).symm
  · rw [hJFormula' t _ (p.map_source h0),p.left_inv h0,hF0 t]

end WP.Topology.RelativeHomeomorphGerm
