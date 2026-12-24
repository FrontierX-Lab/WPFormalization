import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyShift

/-! A single noncommuting axial normalization pair for all boundary holonomies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open WP.V5.Local.CoreCover WP.V5.RootedHolonomy.PositiveFrame
open scoped UpperHalfPlane

structure Pair (P : PeripheralSystem G.val n) (L : Fin n → ℝ) where
  a : Deck G.val
  b : Deck G.val
  first : ∀ ρ : BorderedWP.MarkedRepresentation P L, IsAxial (ρ.val.hom a)
  second : ∀ ρ : BorderedWP.MarkedRepresentation P L, IsAxial (ρ.val.hom b)
  independent : ∀ ρ : BorderedWP.MarkedRepresentation P L,
    ¬ Commute (ρ.val.hom a) (ρ.val.hom b)

include F in
theorem pair_nonempty (i : Fin d₀) : Nonempty (Pair P L) := by
  let a := (D.axis i).deck
  let ρ := rep (F.chart.symm ⟨(fun _ => 1,0),fun _ => zero_lt_one⟩)
  let Γ := ρ.val.hom.range
  let _ : DiscreteTopology Γ := ρ.property.discrete
  let _ : IsCancelSMul Γ ℍ :=
    WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ ρ.property.torsionFree
  have ha := axial F ρ i
  have haOne : ρ.val.hom a ≠ 1 := by
    intro h
    obtain ⟨f,hf,l,hl,hF⟩ := ha
    have he := hF 0
    rw [h,one_smul,zero_add] at he
    have hh := hf.injective he
    linarith only [hh,hl]
  have hAm : ρ.val.hom a ∈ Γ := ⟨a,rfl⟩
  have hNC : ¬ IsCyclic Γ := by
    intro h
    let _ : IsCyclic Γ := h
    exact deck_not_isCyclic_of_finite_area G.val G.property.2
      (isCyclic_of_injective (MonoidHom.ofInjective ρ.property.faithful).toMonoidHom
        (MonoidHom.ofInjective ρ.property.faithful).injective)
  have hMove : ∃ t : Deck G.val, ¬ Commute (ρ.val.hom a) (ρ.val.hom t) := by
    by_contra! h
    obtain ⟨d,_,_,hCent⟩ := exists_cyclic_centralizer Γ (ρ.val.hom a) hAm haOne
    have hSub (x : Γ) : x.val ∈ Subgroup.zpowers d := by
      obtain ⟨w,hw⟩ := x.property
      exact (hCent x.val x.property).mp (hw ▸ h w)
    let f : Γ →* Subgroup.zpowers d :=
      { toFun := fun x => ⟨x.val,hSub x⟩
        map_one' := rfl
        map_mul' _ _ := rfl }
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun g : Subgroup.zpowers d => (g : PSL2)) hxy
    exact hNC (isCyclic_of_injective f hf)
  obtain ⟨t,ht⟩ := hMove
  let b := t * a * t⁻¹
  have hb (u : Raw) : u.val.hom b = u.val.hom t * u.val.hom a * (u.val.hom t)⁻¹ := by
    simp [b]
  have hn : ¬ Commute (ρ.val.hom a) (ρ.val.hom b) := by
    rw [hb]
    exact fun e => ht (commute_of_commute_conjugate Γ _ _ hAm haOne ⟨t,rfl⟩ e)
  refine ⟨a,b,fun u => axial F u i,fun u => ?_,fun u hu => ?_⟩
  · rw [hb]
    exact SupportConjugation.isAxial_conjugate _ _ (axial F u i)
  apply hn
  have h' : a * b = b * a := u.property.faithful (by
    rw [map_mul _ a b,map_mul _ b a,hu.eq])
  exact show ρ.val.hom a * ρ.val.hom b = ρ.val.hom b * ρ.val.hom a by
    rw [← map_mul,← map_mul,h']

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
