import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitCycles

/-! Covering lifts are jointly continuous given continuous initial values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Function
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces


theorem periodic_family_lift {Z E B : Type*}
    [TopologicalSpace Z] [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {s : Set B} (hc : IsCoveringMapOn p s)
    {f : Z → ℝ → B} (hf : Continuous (uncurry f)) (hs : ∀ z a, f z a ∈ s)
    {u : Z → E} (hu : Continuous u) (he : ∀ z, p (u z) = f z 0) :
    ∃ F : Z → ℝ → E, Continuous (uncurry F) ∧
      (∀ z, F z 0 = u z) ∧ ∀ z a, p (F z a) = f z a := by
  have hc' : ∀ z, ∃ F : C(ℝ,E), F 0 = u z ∧ p ∘ F = f z := by
    intro z
    let α : C(ℝ,B) := ⟨f z,hf.comp (continuous_const.prodMk continuous_id)⟩
    exact (hc.existsUnique_continuousMap_lifts α (a₀ := 0) (he z) (hs z)).exists
  choose F hF hp using hc'
  refine ⟨fun z a => F z a,?_,hF,fun z => congrFun (hp z)⟩
  let C₁ := fun t : unitInterval × (Z × ℝ) => (t.2.1,t.1.val * t.2.2)
  let H : C(unitInterval × (Z × ℝ),s) :=
    ⟨fun t => ⟨uncurry f (C₁ t),hs _ _⟩,
      (hf.comp (show Continuous C₁ by unfold C₁; fun_prop)).subtype_mk
        (fun t => hs (C₁ t).1 (C₁ t).2)⟩
  have hU (a : Z × ℝ) : u a.1 ∈ p ⁻¹' s := by
    change p (u a.1) ∈ s
    rw [he]
    exact hs _ _
  let U : C(Z × ℝ,p ⁻¹' s) :=
    ⟨fun a => ⟨u a.1,hU a⟩,(hu.comp continuous_fst).subtype_mk hU⟩
  have hi : ∀ a, H (0,a) = s.restrictPreimage p (U a) := by
    intro a
    apply Subtype.ext
    change f a.1 ((0 : unitInterval).val * a.2) = p (u a.1)
    simp [he]
  let G : unitInterval × (Z × ℝ) → p ⁻¹' s :=
    fun t => ⟨F t.2.1 (C₁ t).2, by
      change (p ∘ F t.2.1) (C₁ t).2 ∈ s
      rw [hp]
      exact hs _ _⟩
  have hm := hc.isCoveringMap_restrictPreimage
  have hG : G = hm.liftHomotopy H U hi := by
    apply (hm.eq_liftHomotopy_iff hi G).mpr
    refine ⟨fun a => ?_,funext fun t => Subtype.ext (congrFun (hp t.2.1) (C₁ t).2),?_⟩
    · exact ((F a.1).continuous.comp
        (show Continuous fun w : unitInterval => w.val * a.2 by fun_prop)).subtype_mk
          (fun t => (G (t, a)).property)
    intro a
    apply Subtype.ext
    change F a.1 ((0 : unitInterval).val * a.2) = u a.1
    simp [hF]
  have hg : Continuous G := by rw [hG]; exact (hm.liftHomotopy H U hi).continuous
  have h : Continuous (fun a : Z × ℝ => (G (1, a)).val) :=
    continuous_subtype_val.comp (hg.comp (continuous_const.prodMk continuous_id))
  change Continuous (fun a : Z × ℝ => F a.1 a.2)
  simpa [G,C₁] using h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
