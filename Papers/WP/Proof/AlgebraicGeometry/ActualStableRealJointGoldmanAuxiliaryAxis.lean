import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWordReadout

/-! Produce a normalized auxiliary axis from a deck element outside the centralizer. -/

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

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


open WP.V5.Local.CoreCover WP.V5.RootedHolonomy.PositiveFrame
open scoped UpperHalfPlane Pointwise


include F in
theorem axis_nontrivial (u : Raw) (j : I₀) : u.val.hom (D.axis j).deck ≠ 1 := by
  intro h
  obtain ⟨f,hf,l,hl,hF⟩ := axial F u j
  have he := hF 0
  rw [h,one_smul,zero_add] at he
  have hh := hf.injective he
  linarith only [hh,hl]

include F in
theorem axis_conjugate (j : I₀) (t : Deck G.val)
    (h : Commute (D.axis j).deck (t * (D.axis j).deck * t⁻¹)) :
    Commute (D.axis j).deck t := by
  let u := rep (F.chart.symm ⟨(fun _ => 1,0),fun _ => zero_lt_one⟩)
  let Γ := u.val.hom.range
  let _ : DiscreteTopology Γ := u.property.discrete
  let _ : IsCancelSMul Γ ℍ :=
    WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ u.property.torsionFree
  have hh := h.map u.val.hom
  rw [map_mul,map_mul,map_inv] at hh
  have hs := commute_of_commute_conjugate Γ _ _ ⟨_,rfl⟩ (axis_nontrivial F u j) ⟨t,rfl⟩ hh
  apply u.property.faithful
  rw [map_mul,map_mul,hs.eq]

include F in
theorem noncentral_axis (j : I₀) :
    ∃ t : Deck G.val, ¬ Commute (D.axis j).deck t := by
  let u := rep (F.chart.symm ⟨(fun _ => 1,0),fun _ => zero_lt_one⟩)
  let Γ := u.val.hom.range
  let _ : DiscreteTopology Γ := u.property.discrete
  let _ : IsCancelSMul Γ ℍ :=
    WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ u.property.torsionFree
  by_contra! h
  obtain ⟨d,_,_,hC⟩ := exists_cyclic_centralizer Γ _ ⟨_,rfl⟩ (axis_nontrivial F u j)
  have hsub (x : Γ) : x.val ∈ Subgroup.zpowers d := by
    obtain ⟨w,hw⟩ := x.property
    exact (hC x.val x.property).mp (hw ▸ (h w).map u.val.hom)
  let f : Γ →* Subgroup.zpowers d :=
    { toFun := fun x => ⟨x.val,hsub x⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : Subgroup.zpowers d => (z : PSL2)) hxy
  let _ : IsCyclic Γ := isCyclic_of_injective f hf
  exact deck_not_isCyclic_of_finite_area G.val G.property.2
    (isCyclic_of_injective (MonoidHom.ofInjective u.property.faithful).toMonoidHom
      (MonoidHom.ofInjective u.property.faithful).injective)

def auxiliaryPair (F : ClassicalFNCoordinates D L) (j : I₀) (t : Deck G.val)
    (h : ¬ Commute (D.axis j).deck t) :
    Pair P L where
  a := (D.axis j).deck
  b := t * (D.axis j).deck * t⁻¹
  first u := axial F u j
  second u := by
    rw [map_mul,map_mul,map_inv]
    exact SupportConjugation.isAxial_conjugate _ _ (axial F u j)
  independent u hu := by
    apply h
    apply axis_conjugate F
    apply u.property.faithful
    rw [map_mul,hu.eq,← map_mul]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
