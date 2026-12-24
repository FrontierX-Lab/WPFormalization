import Papers.WP.Proof.Spectral.Classical.ActualVerticalStripQuarter
import Papers.WP.Proof.Spectral.Classical.ActualHyperbolicCyclicQuarter
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary
import Papers.WP.Proof.Geometry.HoroballPeriodStrip

/-! The true complete quotient of any cyclic subgroup has the sharp quarter
energy bound on compact smooth tests. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCollar Axial.AxisClassification
open WP.V5.Spectral.CuspPhysicalArea

private theorem actual_trivial_cyclic_compact_rayleigh_quarter
    [DiscreteTopology (Subgroup.zpowers (1 : SL(2, ℝ)))] [IsCancelSMul (Subgroup.zpowers (1 : SL(2, ℝ))) ℍ]
    (u : ActualPDE.Surface (Subgroup.zpowers (1 : SL(2, ℝ))) → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable (Subgroup.zpowers (1 : SL(2, ℝ))) u)
    (huK : HasCompactSupport u) :
    let Γ := Subgroup.zpowers (1 : SL(2, ℝ))
    let hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ q, complexSurfaceGradientDensity Γ u hu₁ q ∂OrbitSurface.area Γ := by
  intro Γ hu₁
  have hpInj : Function.Injective (OrbitSurface.projection Γ) := by
    intro x y he
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
    change (a : SL(2, ℝ)) • x = y at ha
    have hMem : (a : SL(2, ℝ)) ∈ (⊥ : Subgroup SL(2, ℝ)) := by
      rw [← Subgroup.zpowers_one_eq_bot]
      exact a.property
    rw [show (a : SL(2, ℝ)) = 1 from hMem, one_smul] at ha
    exact ha
  let height : OrbitSurface Γ → ℝ := Quotient.lift UpperHalfPlane.im
    (fun _ _ h => congrArg UpperHalfPlane.im (hpInj (Quotient.sound h)))
  have hProj (z : ℍ) : height (OrbitSurface.projection Γ z) = z.im := rfl
  have hC : Continuous height := (OrbitSurface.continuous_iff Γ height).mpr UpperHalfPlane.continuous_im
  have hPos (q : OrbitSurface Γ) : 0 < height q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [hProj]
    exact z.im_pos
  refine actual_vertical_strip_compact_rayleigh_quarter Γ 1 univ MeasurableSet.univ hpInj.injOn
    height hC hPos ?_ ?_ u hu huK
  · intro p hp
    change height (OrbitSurface.projection Γ ((1 : SL(2, ℝ)) • physicalPoint 0 p)) = p.2
    rw [one_smul, hProj, (physicalPoint_height_re_im p hp.2).2]
  · apply eq_univ_of_forall
    intro q
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    let p := (z.re, z.im)
    have hP := physicalPoint_height_re_im p z.im_pos
    exact ⟨p, ⟨mem_univ _, z.im_pos⟩, by
      change OrbitSurface.projection Γ ((1 : SL(2, ℝ)) • physicalPoint 0 p) = _
      rw [one_smul, UpperHalfPlane.ext_re_im hP.1 hP.2]⟩

/-- The full positive-height parabolic cylinder, with no artificial lower
horocycle boundary, has the quarter bound on compact smooth tests. -/
theorem actual_parabolic_cyclic_compact_rayleigh_quarter
    (g P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hForm : inFrame P g = unipotent q ∨ inFrame P g = -unipotent q)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ]
    (u : ActualPDE.Surface (Subgroup.zpowers g) → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable (Subgroup.zpowers g) u)
    (huK : HasCompactSupport u) :
    let Γ := Subgroup.zpowers g
    let hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ x, complexSurfaceGradientDensity Γ u hu₁ x ∂OrbitSurface.area Γ := by
  intro Γ hu₁
  let J := parabolicQuotientHomeomorph P g q hForm
  let height (x : OrbitSurface Γ) := Real.exp (J x).2
  have hC : Continuous height := Real.continuous_exp.comp (continuous_snd.comp J.continuous)
  let X := Ico (0 : ℝ) |q|
  have hInj : InjOn (OrbitSurface.projection Γ)
      ((fun p => P • physicalPoint 0 p) '' (X ×ˢ Ioi (0 : ℝ))) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨r, hr, rfl⟩ he
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    change (a : SL(2, ℝ)) • (P • physicalPoint 0 p) = P • physicalPoint 0 r at ha
    rw [← hn, framed_parabolic_zpow P g q hForm] at ha
    have h := (isometry_smul ℍ P).injective ha
    have hX₁ := congrArg UpperHalfPlane.re h
    rw [UpperHalfPlane.vadd_re, (physicalPoint_height_re_im p hp.2).1,
      (physicalPoint_height_re_im r hr.2).1] at hX₁
    have hEq : p.1 + (n : ℝ) * q = r.1 := by linarith only [hX₁]
    have hN : n = 0 := integer_horizontal_reduce_unique q p.1 hq n hp.1 (by rw [hEq]; exact hr.1)
    simpa only [hN, Int.cast_zero, zero_mul, zero_vadd] using ha
  refine actual_vertical_strip_compact_rayleigh_quarter Γ P X measurableSet_Ico hInj
    height hC (fun _ => Real.exp_pos _) ?_ ?_ u hu huK
  · intro p hp
    change Real.exp (J (OrbitSurface.projection Γ (P • physicalPoint 0 p))).2 = p.2
    rw [parabolicQuotientHomeomorph_projection]
    change Real.exp (Real.log (((P⁻¹ : SL(2, ℝ)) • (P • physicalPoint 0 p)).im)) = p.2
    rw [inv_smul_smul, (physicalPoint_height_re_im p hp.2).2, Real.exp_log hp.2]
  · apply eq_univ_of_forall
    intro x
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
    let w : ℍ := P⁻¹ • z
    obtain ⟨n, hn⟩ := exists_integer_horizontal_reduce q w.re hq
    let v : ℍ := ((n : ℝ) * q) +ᵥ w
    let p := (v.re, v.im)
    have hP := physicalPoint_height_re_im p v.im_pos
    refine ⟨p, ⟨?_, v.im_pos⟩, ?_⟩
    · change v.re ∈ X
      simpa only [v, UpperHalfPlane.vadd_re, add_comm] using hn
    · change OrbitSurface.projection Γ (P • physicalPoint 0 p) = OrbitSurface.projection Γ z
      have hPv : physicalPoint 0 p = v := UpperHalfPlane.ext_re_im hP.1 hP.2
      rw [hPv]
      change OrbitSurface.projection Γ (P • (((n : ℝ) * q) +ᵥ w)) = _
      rw [← framed_parabolic_zpow P g q hForm]
      let γ : Γ := ⟨g, Subgroup.mem_zpowers g⟩
      have he := OrbitSurface.projection_smul Γ (γ ^ n) (P • w)
      rw [show P • w = z from smul_inv_smul P z] at he ⊢
      exact he

/-- Any literal complete cyclic quotient has sharp quarter gradient-energy
control for its actual compact smooth representatives. -/
theorem actual_cyclic_compact_rayleigh_quarter
    (g : SL(2, ℝ))
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ]
    (u : ActualPDE.Surface (Subgroup.zpowers g) → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable (Subgroup.zpowers g) u)
    (huK : HasCompactSupport u) :
    let Γ := Subgroup.zpowers g
    let hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ x, complexSurfaceGradientDensity Γ u hu₁ x ∂OrbitSurface.area Γ := by
  by_cases hg : g = 1
  · subst g
    exact actual_trivial_cyclic_compact_rayleigh_quarter u hu huK
  let Γ := Subgroup.zpowers g
  let γ : Γ := ⟨g, Subgroup.mem_zpowers g⟩
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ g γ.property) with hδ | hδ
  · exact actual_hyperbolic_cyclic_compact_rayleigh_quarter g hδ u hu huK
  obtain ⟨P, q, hForm⟩ := exists_signed_unipotent_frame g hδ.symm
  let Δ := conjugatedGroup Γ P
  let : IsCancelSMul Δ ℍ := conjugatedGroup_free Γ P
  let E : Γ ≃* Δ := toFrameEquiv Γ P
  have hne : E γ ≠ 1 := by
    intro he
    have hγ₁ : γ = 1 := E.injective (he.trans (map_one E).symm)
    exact hg (congrArg Subtype.val hγ₁)
  have hq := signed_parameter_ne_zero Δ (E γ) q hne hForm
  exact actual_parabolic_cyclic_compact_rayleigh_quarter g P q hq hForm u hu huK

end WP.V5.Spectral.Classical
