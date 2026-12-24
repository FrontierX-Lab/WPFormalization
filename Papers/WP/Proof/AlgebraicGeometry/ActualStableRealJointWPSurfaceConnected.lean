import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceMaximum

/-! Every smooth algebraic curve in the marked family has connected complex points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface
variable [Smooth C.prestable.projection]
variable {hr C}


omit [Smooth C.prestable.projection] in
theorem separated_by_sections {U : C.prestable.curve.Opens} (hU : IsAffineOpen U)
    {x y : Surface hr C} (hx : ⊤ ≤ x.point ⁻¹ᵁ U) (hy : ⊤ ≤ y.point ⁻¹ᵁ U)
    (h : ∀ t : Γ(C.prestable.curve, U), readSection t x = readSection t y) : x = y := by
  let _ : IsAffine U := hU
  have hu (p : Surface hr C) (hp : ⊤ ≤ p.point ⁻¹ᵁ U) : Set.range p.point ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hp (show w ∈ (⊤ : (G₀).Opens) from trivial)
  let a := IsOpenImmersion.lift U.ι x.point (hu x hx)
  let b := IsOpenImmersion.lift U.ι y.point (hu y hy)
  have ha : a ≫ U.ι = x.point := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ U.ι = y.point := IsOpenImmersion.lift_fac _ _ _
  have he : a = b := by
    apply eval_injective
    apply RingHom.ext
    intro r
    obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso U.topIso.inv).surjective r
    have ht := h t
    unfold readSection at ht
    rw [dite_eq_left hx, dite_eq_left hy,
      actualMarkedOpenEvaluation_factorization x.point U hx a ha,
      actualMarkedOpenEvaluation_factorization y.point U hy b hb] at ht
    exact ht
  exact Surface.ext (ha.symm.trans ((congrArg (· ≫ U.ι) he).trans hb))

theorem component_nonsingleton (p : Surface hr C) :
    ∃ y ∈ connectedComponent p, y ≠ p := by
  obtain ⟨D, hd⟩ := covered hr C p
  let e := diskChart hr C D
  have ht := e.symm.continuousAt (e.map_source hd)
  rw [ContinuousAt, e.left_inv hd] at ht
  have hm : ∀ᶠ z in 𝓝 (e p), e.symm z ∈ connectedComponent p ∧ z ∈ e.target :=
    (ht.eventually ((component_open p).eventually_mem mem_connectedComponent)).and
      (e.open_target.eventually_mem (e.map_source hd))
  obtain ⟨z, ⟨hz, hw⟩, hn⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({e p} : Set ℂ)ᶜ))).exists
  exact ⟨e.symm z, hz, fun he => hn ((e.right_inv hw).symm.trans (congrArg e he))⟩

variable (hr C)

/-- Compact connectedness in the topology of the analytic disk atlas. -/
theorem connected : ConnectedSpace (Surface hr C) := by
  obtain ⟨a, U, hU, ha⟩ := affine_puncture hr C
  have hm (p : Surface hr C) : a ∈ connectedComponent p := by
    by_contra hn
    have hu : ∀ x ∈ connectedComponent p, ⊤ ≤ x.point ⁻¹ᵁ U :=
      fun x hx => ha x (fun he => hn (he ▸ hx))
    obtain ⟨y, hy, hne⟩ := component_nonsingleton p
    exact hne (separated_by_sections hU (hu y hy) (hu p mem_connectedComponent)
      (fun t => section_constant t p hu y hy))
  have h : PreconnectedSpace (Surface hr C) := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro x
    apply Set.eq_univ_of_forall
    intro y
    rw [connectedComponent_eq (hm x), ← connectedComponent_eq (hm y)]
    exact mem_connectedComponent
  exact { toPreconnectedSpace := h, toNonempty := ⟨a⟩ }

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
