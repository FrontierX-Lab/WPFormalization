import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSourceCuspCatalogue

/-! The actual ordinary cusp cutoff is evaluated in the explicit moving
normalized charts, through a literal deck lift and the original projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private theorem actual_ordinary_unit_frame_displacement (s : ℝ≥0) (i : Fin 2)
    (x : ℍ) (e : ℝ) (he : 0 < e) :
    let a := originalOrdinaryCuspPrimitive s i
    let P := originalOrdinaryCuspFrame s i
    x ∈ displacementRegion a.val e ↔ uniformHeight e < (P⁻¹ • x).im := by
  intro a P
  rw [mem_displacementRegion_iff_actual_height P a.val 1 e he
    (Or.inl (original_ordinary_cusp_frame_period_one s i)) x]
  simp only [actualHorocycleHeight,uniformHeight,abs_one]

/-- The original explicit normalized cusp chart projects exactly onto
the corresponding actual class region at every positive displacement level. -/
theorem original_ordinary_cusp_region_explicit_frame
    (s : ℝ≥0) (i : Fin 2) (e : ℝ) (he : 0 < e) :
    let Γ := sourceGroup s
    let a := originalOrdinaryCuspPrimitive s i
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
    let P := originalOrdinaryCuspFrame s i
    OrbitSurface.projection Γ '' ((fun x : ℍ => P • x) '' {x : ℍ | uniformHeight e < x.im}) =
      cuspClassRegionAt Γ e c := by
  intro Γ a c P
  have hV : (fun x : ℍ => P • x) '' {x : ℍ | uniformHeight e < x.im} =
      displacementRegion a.val e := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      apply (actual_ordinary_unit_frame_displacement s i (P • y) e he).mpr
      change uniformHeight e < (P⁻¹ • (P • y)).im
      rwa [inv_smul_smul]
    · intro hz
      refine ⟨P⁻¹ • z,(actual_ordinary_unit_frame_displacement s i z e he).mp hz,?_⟩
      exact smul_inv_smul P z
  rw [hV,cuspClassRegionAt_representative]
  let b := cuspClassPrimitive Γ c
  have hb : (Quotient.mk (parabolicCuspSetoid Γ) a : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) b := (Quotient.out_eq c).symm
  obtain ⟨g,hg⟩ := (parabolicCuspClass_eq_iff Γ a b).mp hb
  exact (cuspRegion_eq_of_conjugate_or_inverse Γ e a.val b.val ⟨g,hg⟩)

/-- The literal cutoff on the chosen cusp region is the original moving
height profile in the explicit normalized frame, with the same quotient point. -/
theorem original_ordinary_cusp_cutoff_explicit_frame
    (s : ℝ≥0) (i : Fin 2) (e : ℝ) (he : 0 < e)
    (χQ : OrbitSurface (sourceGroup s) → ℝ) (f : ℝ → ℝ) :
    let Γ := sourceGroup s
    let a := originalOrdinaryCuspPrimitive s i
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
    let P := originalOrdinaryCuspFrame s i
    (∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val e,
      χQ (OrbitSurface.projection Γ x) = f (((classUnitFrame Γ c)⁻¹ • x).im)) →
    ∀ y : ℍ, uniformHeight e < y.im →
      χQ (OrbitSurface.projection Γ (P • y)) = f y.im := by
  intro Γ a c P hχ y hy
  obtain ⟨g,σ,hσ,hRead⟩ := original_ordinary_cusp_frame_class_readout s i
  let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
  let x := P • y
  let z : ℍ := g⁻¹ • x
  have hHeight : ((classUnitFrame Γ c)⁻¹ • z).im = y.im := by
    change ((classUnitFrame Γ c)⁻¹ • ((g : SL(2, ℝ))⁻¹ • (P • y))).im = _
    rw [← mul_smul,← mul_inv_rev]
    have h := (hRead x).1
    change (Q⁻¹ • (P • y)).im = (P⁻¹ • (P • y)).im at h
    rw [inv_smul_smul] at h
    exact h
  have hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val e :=
    (classUnitFrame_displacement_iff Γ c z e he).mpr (by rwa [hHeight])
  have hProjection : OrbitSurface.projection Γ z = OrbitSurface.projection Γ x :=
    OrbitSurface.projection_smul Γ g⁻¹ x
  change χQ (OrbitSurface.projection Γ x) = _
  rw [← hProjection,hχ z hz,hHeight]

end WP.V5.Spectral.SchulzeExact
