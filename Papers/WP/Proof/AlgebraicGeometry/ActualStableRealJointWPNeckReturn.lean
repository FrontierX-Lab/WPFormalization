import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckInsideChamber

/-! A single conjugator identifies every returning word on a patch outside the short wall. -/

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

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier
open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory
open scoped Pointwise
open Physical Physical.Surgery
variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D 0) (i : Fin (WP.dimension g n))
    (ρ σ : BorderedWP.MarkedRepresentation P 0)
local notation "Γ" => markedImage ρ
local notation "ψ" => markedReferenceDeckEquiv ρ
local notation "a₀" => D.axis i
local notation "s₀" => D.sides i
local notation "Word" => Deck R.val

theorem wall_avoidance (b : PSLAxis (Γ)) (hb : b.deck = (ψ) (a₀).deck)
    {U : Set ℍ} (ha : ∀ z ∈ U, ∀ d : Word,
      physicalLength (ρ.val.hom (a₀).deck) <
        dist (ρ.val.hom d • z) (ρ.val.hom (a₀).deck • ρ.val.hom d • z)) :
    U ⊆ cutComplement b := by
  intro z hz h
  obtain ⟨d,y,⟨t,rfl⟩,hd⟩ := Set.mem_iUnion.mp h
  obtain ⟨w,rfl⟩ := (ψ).surjective d
  change ρ.val.hom w • b.axis t = z at hd
  have hv := ha z hz w⁻¹
  rw [← hd,map_inv,inv_smul_smul] at hv
  have he : physicalLength (ρ.val.hom (a₀).deck) = b.period := by
    rw [axisPeriodTranslationLength (Γ) b,hb]
    rfl
  have hy : ρ.val.hom (a₀).deck • b.axis t = b.axis (t + b.period) := by
    rw [← b.translates,hb]
    rfl
  rw [he,hy,b.isometry.dist_eq,Real.dist_eq,sub_add_cancel_left,abs_neg,
    abs_of_pos b.period_pos] at hv
  exact lt_irrefl _ hv

include F in
theorem returning_shore {U : Set ℍ} (hu : IsPreconnected U) (hn : U.Nonempty)
    (ha : ∀ z ∈ U, ∀ d : Word, physicalLength (ρ.val.hom (a₀).deck) <
      dist (ρ.val.hom d • z) (ρ.val.hom (a₀).deck • ρ.val.hom d • z)) :
    ∃ c : Word, (∀ d : Word, ∀ z ∈ U, ρ.val.hom d • z ∈ U →
        c⁻¹*d*c ∈ FN.componentStabilizer (a₀) (s₀).left) ∨
      (∀ d : Word, ∀ z ∈ U, ρ.val.hom d • z ∈ U →
        c⁻¹*d*c ∈ FN.componentStabilizer (a₀) (s₀).right) := by
  obtain ⟨b,S,hb,hb'⟩ := realized_side F i ρ
  obtain ⟨v,w,hv,_,hw,_⟩ := crossing_words F i
  obtain ⟨hl,hr⟩ := Sphere.Monodromy.DiskTurn.marked_stabilizers ρ (s₀) S
    (D.simple i) hb' hb ⟨v,hv,hw⟩
  obtain ⟨c,hc⟩ := inside_chamber b S hb' hu hn (wall_avoidance i ρ b hb ha)
  obtain ⟨k,rfl⟩ := (ψ).surjective c
  refine ⟨k,hc.imp (fun h d z hz hd => ?_) (fun h d z hz hd => ?_)⟩
  · rw [← hl,map_mul,map_mul,map_inv]
    exact h ((ψ) d) z hz hd
  rw [← hr,map_mul,map_mul,map_inv]
  exact h ((ψ) d) z hz hd

include F in
theorem returning_twist {U : Set ℍ} (hu : IsPreconnected U) (hn : U.Nonempty)
    (ha : ∀ z ∈ U, ∀ d : Word, physicalLength (ρ.val.hom (a₀).deck) <
      dist (ρ.val.hom d • z) (ρ.val.hom (a₀).deck • ρ.val.hom d • z))
    (t : ℝ) (hw : BorderedWP.PhysicalTwistRelation D i ρ σ t) :
    ∃ k : PSL2, ∀ d : Word, ∀ z ∈ U, ρ.val.hom d • z ∈ U →
      σ.val.hom d = k * ρ.val.hom d * k⁻¹ := by
  obtain ⟨B,hB⟩ := hw
  have hS : SeparatingTwistRelation (s₀) ρ.val σ.val B t := by
    rcases hB with h|⟨s,_,h⟩
    · exact h.2
    exact cut_side_readout_of_nonseparatingTwistRelation s ρ.val σ.val B t h
  obtain ⟨c,hc⟩ := returning_shore F i ρ hu hn ha
  obtain ⟨b,hb⟩ : ∃ b : PSL2, ∀ d : Word, ∀ z ∈ U, ρ.val.hom d • z ∈ U →
      σ.val.hom (c⁻¹*d*c) = b * ρ.val.hom (c⁻¹*d*c) * b⁻¹ := by
    rcases hc with hl|hr
    · refine ⟨1,fun d z hz hd => ?_⟩
      rw [one_mul,inv_one,mul_one]
      exact hS.2.1 ⟨_,hl d z hz hd⟩
    exact ⟨_,fun d z hz hd => hS.2.2 ⟨_,hr d z hz hd⟩⟩
  refine ⟨σ.val.hom c * b * (ρ.val.hom c)⁻¹,fun d z hz hd => ?_⟩
  have he := hb d z hz hd
  simp only [map_mul,map_inv] at he
  calc
    _ = σ.val.hom c * ((σ.val.hom c)⁻¹ * σ.val.hom d * σ.val.hom c) * (σ.val.hom c)⁻¹ := by group
    _ = _ := by rw [he]; group


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
