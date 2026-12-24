import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSquaredEndPartition
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius

/-! An invariant genuine radial expression descends smoothly through
all of its original quotient lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Set Filter Function
open scoped ContDiff UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle

variable (Γ : Subgroup SL(2, ℝ))

/-- The physical expression selected from any lift in the end chart. -/
def actualDescendedEndRadial (V : Set ℍ) (f : ℂ → ℝ) (q : OrbitSurface Γ) : ℝ :=
  if h : q ∈ OrbitSurface.projection Γ '' V then f (h.choose : ℍ) else 0

/-- The descended value is the exact physical radial expression on each
lift of the original chart. -/
theorem actualDescendedEndRadial_projection (V : Set ℍ) (f : ℂ → ℝ)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      f (x : ℂ) = f (y : ℂ)) (x : ℍ) (hx : x ∈ V) :
    actualDescendedEndRadial Γ V f (OrbitSurface.projection Γ x) = f (x : ℂ) := by
  let h : OrbitSurface.projection Γ x ∈ OrbitSurface.projection Γ '' V := ⟨x,hx,rfl⟩
  rw [actualDescendedEndRadial,dite_eq_left h]
  exact hFibre h.choose h.choose_spec.1 x hx h.choose_spec.2

private theorem mobius_eq_coe_action (g : Γ) (z : ℍ) :
    mobiusComplex (g : SL(2, ℝ)) (z : ℂ) = ((g • z : ℍ) : ℂ) := by
  unfold mobiusComplex
  rw [UpperHalfPlane.ofComplex_apply]
  rfl

/-- All lifts of each actual end chart use the exact descended smooth
radial coordinate, including those outside the chosen fundamental strip. -/
theorem contDiffOn_actualDescendedEndRadial (V : Set ℍ) (hV : IsOpen V) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (((↑) : ℍ → ℂ) '' V))
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      f (x : ℂ) = f (y : ℂ)) :
    ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (actualDescendedEndRadial Γ V f))
      (actualRadialUpstairsChart Γ (OrbitSurface.projection Γ '' V)) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,he⟩ := hz
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp he.symm
  let M := mobiusComplex (g : SL(2, ℝ))
  let O := ((↑) : ℍ → ℂ) '' V
  have hO : IsOpen O := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hV
  have hM : AnalyticAt ℂ M (z : ℂ) := by
    have h := UpperHalfPlane.analyticAt_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) (by simp) z
    exact h
  have hMw : M (z : ℂ) = (w : ℂ) :=
    (mobius_eq_coe_action Γ g z).trans (congrArg ((↑) : ℍ → ℂ) hg)
  have hOmem : M (z : ℂ) ∈ O := ⟨w,hw,hMw.symm⟩
  have hComp : ContDiffAt ℝ ∞ (f ∘ M) (z : ℂ) :=
    ((hf _ hOmem).contDiffAt (hO.mem_nhds hOmem)).comp _ (hM.contDiffAt.restrict_scalars ℝ)
  apply (hComp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
    hM.continuousAt (hO.mem_nhds hOmem)] with v hv hMv
  let x : ℍ := ⟨v,hv⟩
  have hMgv : M v = ((g • x : ℍ) : ℂ) := mobius_eq_coe_action Γ g x
  obtain ⟨y,hy,hY⟩ := hMv
  have hG : g • x ∈ V := by
    have hxy := UpperHalfPlane.coe_injective (hMgv.symm.trans hY.symm)
    exact hxy ▸ hy
  change actualRadialUpperLift Γ (actualDescendedEndRadial Γ V f) v = f (M v)
  have hv' : 0 < v.im := hv
  rw [actualRadialUpperLift,dite_eq_left hv',hMgv]
  change actualDescendedEndRadial Γ V f (OrbitSurface.projection Γ x) = f ((g • x : ℍ) : ℂ)
  rw [← OrbitSurface.projection_smul Γ g x]
  exact actualDescendedEndRadial_projection Γ V f hFibre (g • x) hG

end WP.V5.Spectral.SchulzeExact
