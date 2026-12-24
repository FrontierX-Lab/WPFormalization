import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteEquivariant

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

open WP.V5.Local.Joint

include hc hH in
theorem signed (p a : D₁) (ha : pslConjugateOrInverse p a)
    (b : Δ) (hb : ∃ c : Δ, ∀ z : ℍ, H (σ.val.hom p • z) =
      ((c * b * c⁻¹ : Δ) : SL₂) • H z) :
    ∃ d : Δ, (∃ t : Δ, d = t * b * t⁻¹ ∨ d = t * b⁻¹ * t⁻¹) ∧
      ∀ z : ℍ, H (σ.val.hom a • z) = (d : SL₂) • H z := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨c,hc'⟩ := hb
  obtain ⟨v,hv⟩ := deck_action hr B e f H hc hH u
  have hi (z : ℍ) : H (σ.val.hom u⁻¹ • z) = (v.val)⁻¹ • H z := by
    rw [eq_inv_smul_iff,← hv,map_inv,smul_inv_smul]
  rcases hu with rfl|rfl
  · refine ⟨_,⟨v*c,Or.inl rfl⟩,fun z => ?_⟩
    rw [map_mul,map_mul,mul_smul,mul_smul,hv,hc',hi]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,mul_smul]
  have hj (z : ℍ) : H (σ.val.hom p⁻¹ • z) =
      (((c * b * c⁻¹ : Δ) : SL₂))⁻¹ • H z := by
    rw [eq_inv_smul_iff,← hc',map_inv,smul_inv_smul]
  refine ⟨_,⟨v*c,Or.inr rfl⟩,fun z => ?_⟩
  rw [map_mul,map_mul,mul_smul,mul_smul,hv,hj,hi]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_smul]

include hc hH in
theorem forgotten (a : D₁) (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (z : ℍ) : H (σ.val.hom a • z) = H z := by
  have hh := period hr B e f H hc hH 0 1 (by
    intro E hE
    simpa using filled_lift hr f E (fun j hj => point_ordinary hr B j (hE.symm.trans hj)))
  obtain ⟨d,⟨t,ht⟩,hd⟩ := signed hr B e f H hc hH _ _ ha 1 hh
  have he : d = 1 := by simpa using ht
  simpa [he] using hd z

include hc hH in
theorem retained (i : Fin n) (b : D₁) (hb : pslConjugateOrInverse ((P₁).generator i.succ) b) :
    ∃ d : Δ, (∃ t : Δ, d = t * (word ρ i).val * t⁻¹ ∨ d = t * (word ρ i).val⁻¹ * t⁻¹) ∧
      ∀ z : ℍ, H (σ.val.hom b • z) = (d : SL₂) • H z := by
  apply signed hr B e f H hc hH _ _ hb
  apply period hr B e f H hc hH
  intro E hE
  obtain ⟨v,R,hv⟩ := end_lift hr f E i (hE.trans (B.marks i))
  refine ⟨v,R,fun z hz => ⟨(hv z hz).1,(hv z hz).2.1,?_⟩⟩
  rw [(hv z hz).2.2,← word_deck]
  rfl

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
