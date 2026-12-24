import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl

/-! An oriented marking with analytic germs at the specified ordinary point and all labels. -/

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

namespace Path

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

def Equivariant (F : ℍ ≃ₜ ℍ) (ρ : Raw) : Prop :=
  ∀ (a : Deck (Rₙ).val) z, F ((a : PSL2) • z) = ρ.val.hom a • F z

def BasedPlane (D : Uₙ) [Smooth D.prestable.projection] (E : Cₛ ≃ₜ Surface h D)
    (L : ℍ ≃ₜ ℍ) :=
  (∀ j, E (referenceCentre (Pₙ) j) = marked h j) ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ π₀) ∘ L.symm)

theorem based (C : Uₙ) [Smooth C.prestable.projection] (E : Cₛ ≃ₜ Surface h C)
    (he : ∀ j, E (referenceCentre Pₙ j) = marked h j)
    {z : ℍ} (hz : PositiveGerm E (π₀ z))
    (hE : ∀ j, PositiveGerm E (referenceCentre Pₙ j)) :
    ∃ (r : Raw) (F : ℍ ≃ₜ ℍ), Equivariant h F r ∧ IsotopicToIdentity F ∧
      BasedPlane h C E F ∧ UniformizedBy h C r := by
  obtain ⟨ρ,F,ha,ho,hf,hu⟩ := signed_marking Pₙ hz (fun i => Or.inl (hE i))
  have hc := marked_ends Pₙ F hu
  let r : Raw := ⟨ρ, (actual_zero_mixedAdmissible_iff Pₙ ρ).mpr (admissible Pₙ ρ F ha ho hc)⟩
  obtain ⟨K,hK⟩ := analytic_filling r E F ha hc hf
  refine ⟨r,F,ha,ho,⟨he,hf⟩,K,fun j => ?_⟩
  rw [← he j,hK]

theorem start (C : Uₙ) [Smooth C.prestable.projection] :
    ∃ (E : Cₛ ≃ₜ Surface h C) (z : ℍ) (r : Raw) (F : ℍ ≃ₜ ℍ),
      PositiveGerm E (π₀ z) ∧ (∀ j, PositiveGerm E (referenceCentre Pₙ j)) ∧
      Equivariant h F r ∧ IsotopicToIdentity F ∧ BasedPlane h C E F := by
  let _ := connected h C
  obtain ⟨V'⟩ := (model_iff h C g).mpr (singular_euler h C)
  have hm : Function.Injective (Surface.marked h (C := C)) := by
    intro a b h
    by_contra hn
    have he : C.prestable.marks a = C.prestable.marks b := congrArg Surface.point h
    have hd := C.prestable.disjoint hn
    change Disjoint (Set.range (C.prestable.marks a)) (Set.range (C.prestable.marks b)) at hd
    rw [he] at hd
    obtain ⟨p, hp⟩ := Set.range_nonempty (C.prestable.marks b)
    exact Set.disjoint_left.mp hd hp hp
  obtain ⟨E,w,hw,hE⟩ := model_marking _ (actualWPPants g n h) h V' _ hm
  have hs := positive_signed Pₙ hw (fun j => (hE j).2)
  obtain ⟨z,hz⟩ := positive_reference hw
  obtain ⟨r,F,he,ho,hb,_⟩ := based h C E (fun j => (hE j).1) hz hs
  exact ⟨E,z,r,F,hz,hs,he,ho,hb⟩

theorem BasedPlane.rotate (D : Uₙ) [Smooth D.prestable.projection] {E : Cₛ ≃ₜ Surface h D}
    {L : ℍ ≃ₜ ℍ} (hb : BasedPlane h D E L) (T : SL₂) :
    BasedPlane h D E (L.trans (Homeomorph.smul T)) := by
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => T⁻¹ • z) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ T⁻¹) (by simp)
  exact ⟨hb.1, hb.2.comp hs⟩


end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
