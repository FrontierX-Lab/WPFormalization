import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteOrdinary

/-! Peripheral monodromy in a smooth family under deletion of the first marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Deletion

open Sphere Function.Periodic Physical.Liouville
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
local notation "SL₂" => SL(2, ℝ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
variable {C : StableMarkedCurveFamily G₀ g n} [Smooth C.prestable.projection]
local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => BorderedWP.MarkedRepresentation Pₙ 0
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0}
local notation "Δ" => linearGroup (markedImage ρ)
local notation "π₁" => OrbitSurface.projection Δ
local notation "Fₙ" => actualWPStableFN g n hr 0 (fun _ => le_rfl)


variable (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem translate_lifts (u v : ℂ → ℍ) (r : ℝ)
    (h : ∀ z : ℂ, z.re < r → ContinuousAt u z ∧ ContinuousAt v z ∧
      OrbitSurface.projection Γ (u z) = OrbitSurface.projection Γ (v z)) :
    ∃ a : Γ, ∀ z : ℂ, z.re < r → (a : SL₂) • u z = v z := by
  let A := {z : ℂ | z.re < r}
  have ha : IsPreconnected A := (convex_halfSpace_lt Complex.reLm.isLinear r).isPreconnected
  let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp ha
  let w : A := ⟨↑(r - 1),by simp [A]⟩
  obtain ⟨a,he⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (h w w.property).2.2
  have hu : Continuous (fun z : A => (a : SL₂) • u z) := by
    apply (isometry_smul ℍ _).continuous.comp
    exact continuous_iff_continuousAt.mpr fun z =>
      (h z z.property).1.comp continuous_subtype_val.continuousAt
  have hv : Continuous (fun z : A => v z) := continuous_iff_continuousAt.mpr fun z =>
    (h z z.property).2.1.comp continuous_subtype_val.continuousAt
  have hh := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq hu hv (by
    funext z
    exact (OrbitSurface.projection_smul Γ a _).trans (h z z.property).2.2) w he
  exact ⟨a,fun z hz => congrFun hh ⟨z,hz⟩⟩

theorem read_period (H : ℍ → ℍ) (hc : Continuous H) (a : SL₂) (b : Γ)
    (hp : ∀ x : ℍ, OrbitSurface.projection Γ (H (a • x)) = OrbitSurface.projection Γ (H x))
    (u v : ℂ → ℍ) (r : ℝ)
    (h : ∀ z : ℂ, z.re < r → ContinuousAt u z ∧ ContinuousAt v z ∧
      OrbitSurface.projection Γ (H (u z)) = OrbitSurface.projection Γ (v z) ∧
      u (z + p₀) = a • u z ∧ v (z + p₀) = (b : SL₂) • v z) :
    ∃ c : Γ, ∀ x : ℍ, H (a • x) = ((c * b * c⁻¹ : Γ) : SL₂) • H x := by
  obtain ⟨c,hc'⟩ := translate_lifts Γ v (H ∘ u) r (fun z hz =>
    ⟨(h z hz).2.1,hc.continuousAt.comp (h z hz).1,(h z hz).2.2.1.symm⟩)
  let z : ℂ := ↑(r - 1)
  have hz : z.re < r := by simp [z]
  have hz' : (z + p₀).re < r := by simpa using hz
  let d := c * b * c⁻¹
  have he : H (a • u z) = (d : SL₂) • H (u z) := by
    change H (a • u z) = (d : SL₂) • (H ∘ u) z
    rw [← hc' z hz,← (h z hz).2.2.2.1,← Function.comp_apply (f := H) (g := u),
      ← hc' _ hz',(h z hz).2.2.2.2]
    simp only [d,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
  refine ⟨c,fun x => congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (hc.comp (isometry_smul ℍ a).continuous) ((isometry_smul ℍ (d : SL₂)).continuous.comp hc)
    ?_ (u z) he) x⟩
  funext y
  exact (hp y).trans (OrbitSurface.projection_smul Γ d _).symm

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
