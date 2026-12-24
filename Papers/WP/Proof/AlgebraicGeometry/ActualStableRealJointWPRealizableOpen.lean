import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableInterior
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCenter

/-! Openness of the actual algebraic locus from one-sided Jacobian sign and isolated fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)

theorem isOpen_realizable_of_local
    (hopen : ∀ {r : ℕ} (f : (Fin r → ℝ) → (Fin r → ℝ)) (x : Fin r → ℝ),
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ 0 ≤ (fderiv ℝ f y).det ∧
        ∀ᶠ z in 𝓝[≠] y, f z ≠ f y) → Filter.map f (𝓝 x) = 𝓝 (f x))
    (hm : AlgebraicMaps h)
    (j : Fin d₀) (R : Cut (Dₙ) j) (hp : ∀ a ∈ ends R, ForwardEnd (Pₙ) a)
    (hl : (ends R).length = n) (α : Iₙ → V → Alt d₀ 2)
    (hread : ∀ i, ∀ x ∈ smoothOpen h i, ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection,
        UniformizedBy h (Yₙ i z) (f z)) ∧
      ∀ v w, α i x ![v, w] =
        -surfaceFunctional hf R (fun a ha => (hp a ha).peripheral) w v)
    (hα : ∀ i, ∀ x ∈ smoothOpen h i, 0 ≤ liouville (α i x)) :
    IsOpen {r | Realizable h r} := by
  obtain ⟨F,hF⟩ := common_center h j R hp hl
  apply isOpen_iff_mem_nhds.mpr
  rintro r ⟨Y,hY,hr⟩
  obtain ⟨i,z,hz,⟨e⟩⟩ := (domains h).covers (atlas h) Y
  let c := complexify d₀
  let x := c.symm z
  have he : Nonempty (Y ⟶ (Yₙ i x)) := by
    change Nonempty (Y ⟶ (domains h).curve i (c (c.symm z)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨e⟩
  have hx : x ∈ smoothOpen h i :=
    ⟨(c.apply_symm_apply z).symm ▸ hz,smooth_transfer he.some hY⟩
  obtain ⟨u,hu,ht,_⟩ := hread i x hx
  obtain ⟨hs,hh⟩ := ht.self_of_nhds
  apply realizable_interior h F x u (ht.mono fun y hy => ⟨_,hy⟩) _
    r (UniformizedBy.arrow h he.some r (u x) hr hh)
  apply hopen
  filter_upwards [regular_near hu,ht.eventually_nhds,(smooth_open h i).eventually_mem hx]
    with y hy ht' hsy
  obtain ⟨t,hty,hh',he'⟩ := hread i y hsy
  have hg : ∀ᶠ z in 𝓝 y, toModuli (u z) = toModuli (t z) := by
    filter_upwards [ht',hh'] with z hz hz'
    obtain ⟨_,h₁⟩ := hz
    obtain ⟨_,h₂⟩ := hz'
    exact UniformizedBy.unique h _ _ h₁ h₂
  obtain ⟨ha,hb⟩ := hF u t y hy hty hg
  refine ⟨oriented_smooth F ha,?_,?_⟩
  · rw [oriented_determinant F ha (α i y) (fun v w => (he' v w).trans (congrArg Neg.neg
      (hb v w).symm))]
    exact hα i y hsy
  filter_upwards [isolated_class h hm hsy u ht'] with z hz heq
  exact hz (oriented_injective F heq)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
