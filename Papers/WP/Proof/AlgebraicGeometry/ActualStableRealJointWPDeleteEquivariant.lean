import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteDisk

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


open Collision (stable_succ dimension_succ)
open Clutch.Contract Tail
variable (B : Lift hr C) [Smooth B.source.prestable.projection]
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
variable {σ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0}
local notation "Γ₁" => linearGroup (markedImage σ)
local notation "π₀" => OrbitSurface.projection Γ₁

variable (e : UniformizedBy (stable_succ hr) B.source σ) (f : UniformizedBy hr C ρ)
    (H : ℍ → ℍ) (hc : Continuous H)
    (hH : ∀ z, (f.choose.symm (oldPoint (linearGroup (markedImage ρ))
      (OrbitSurface.projection _ (H z)))).point =
      (e.choose.symm (oldPoint (linearGroup (markedImage σ))
        (OrbitSurface.projection _ z))).point ≫ B.contract)

include hH in
theorem projected_equal (x y : ℍ) (he : (π₀) x = (π₀) y) :
    (π₁) (H x) = (π₁) (H y) := by
  apply (oldPoint_isOpenEmbedding (Δ)).injective
  apply f.choose.symm.injective
  apply Surface.ext
  refine (hH x).trans (Eq.trans ?_ (hH y).symm)
  rw [he]

include hc hH in
theorem deck_action (a : D₁) :
    ∃ c : Δ, ∀ x : ℍ, H (σ.val.hom a • x) = (c : SL₂) • H x := by
  let d := Realizable.lift σ a
  have he (x : ℍ) : π₁ (H x) = π₁ (H ((d : SL₂) • x)) :=
    projected_equal hr B e f H hH _ _ (OrbitSurface.projection_smul (Γ₁) d x).symm
  obtain ⟨c,hc'⟩ := (OrbitSurface.projection_eq_iff (Δ) _ _).mp (he UpperHalfPlane.I)
  have hh := (OrbitSurface.projection_isCoveringMap (Δ)).eq_of_comp_eq
    ((isometry_smul ℍ (c : SL₂)).continuous.comp hc)
    (hc.comp (isometry_smul ℍ (d : SL₂)).continuous)
    (by funext x; exact (OrbitSurface.projection_smul (Δ) c _).trans (he x))
    UpperHalfPlane.I hc'
  refine ⟨c,fun x => ?_⟩
  rw [← Realizable.lift_smul σ a]
  exact (congrFun hh x).symm

include hc hH in
theorem period (t : Fin (n + 1)) (b : Δ)
    (hb : ∀ E : Disk C.prestable.projection,
      E.point 0 = B.source.prestable.marks t ≫ B.contract →
      ∃ (v : ℂ → ℍ) (R : ℝ), ∀ z : ℂ, z.re < R →
        ContinuousAt v z ∧ (f.choose.symm (oldPoint (Δ) (π₁ (v z)))).point =
          E.point (Complex.exp z) ∧ v (z + p₀) = (b : SL₂) • v z) :
    ∃ c : Δ, ∀ x : ℍ, H (σ.val.hom ((P₁).generator t) • x) =
      ((c * b * c⁻¹ : Δ) : SL₂) • H x := by
  obtain ⟨D,E,hd,he⟩ := matching_disks hr B t
  obtain ⟨u,R,hu⟩ := end_lift h₁ e D t hd
  obtain ⟨v,S,hv⟩ := hb E ((he 0).trans (by rw [hd]))
  let a := Realizable.lift σ ((P₁).generator t)
  simp_rw [← Realizable.lift_smul]
  apply read_period (Δ) H hc (a : SL₂) b _ u v (min R S)
  · intro z hz
    obtain ⟨hu,he₁,h₁'⟩ := hu z (lt_min_iff.mp hz).1
    obtain ⟨hv,he₂,h₂'⟩ := hv z (lt_min_iff.mp hz).2
    refine ⟨hu,hv,?_,h₁'.trans (Realizable.lift_smul _ _ _).symm,h₂'⟩
    apply (oldPoint_isOpenEmbedding (Δ)).injective
    apply f.choose.symm.injective
    apply Surface.ext
    refine (hH (u z)).trans (Eq.trans ?_ he₂.symm)
    rw [he₁,he]
  intro x
  exact projected_equal hr B e f H hH _ _ (OrbitSurface.projection_smul (Γ₁) a x)

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
