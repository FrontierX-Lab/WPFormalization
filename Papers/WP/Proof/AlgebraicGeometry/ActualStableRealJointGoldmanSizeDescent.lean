import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFrameSize

/-! Construct the unique scalar correction on unmarked moduli from invariant local differences. -/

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


theorem chart_rep (J : Identification g C) (q : M₀) :
    ∃ (i : Idx) (y : V) (hy : y ∈ smoothOpen hr i),
      J.proj ((domains hr).curve i (c₀ y)) hy.2 = q := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep q
  obtain ⟨Y,hY,hq,_⟩ := J.realize (toMarkedClass r)
  obtain ⟨i,z,hz,⟨e⟩⟩ := (domains hr).covers (atlas hr) Y
  let y := (c₀).symm z
  have hy : c₀ y = z := (c₀).apply_symm_apply _
  have he : Nonempty (Y ⟶ (domains hr).curve i (c₀ y)) := by
    rw [hy]
    exact ⟨e⟩
  have hm : y ∈ smoothOpen hr i := by
    refine ⟨hy.symm ▸ hz,?_⟩
    let b := Groupoid.inv he.some
    rw [← b.hom_over]
    change Smooth (b.iso.hom ≫ Y.prestable.projection)
    infer_instance
  exact ⟨i,y,hm,((J.classify Y _ hY hm.2).mpr he).symm.trans hq⟩

theorem descend_weight (J : Identification g C) {w : Idx → V → ℝ}
    (hw : InvariantDifference hr L w) : ∃! H : M₀ → ℝ,
      ∀ i, ∀ y ∈ smoothOpen hr i, corrected hr J H i y = w i y := by
  choose j z hz he using (chart_rep (hr := hr) J)
  let H : M₀ → ℝ := fun q =>
    w (j q) (z q) - (referenceMetrics hr).weight L (j q) (z q)
  refine ⟨H,?_,?_⟩
  · intro k y hy
    let q := J.proj ((domains hr).curve k (c₀ y)) hy.2
    have hi := (J.classify _ _ hy.2 (hz q).2).mp (he q).symm
    obtain ⟨a,ha,hb,hu,hv⟩ :=
      ((charts hr).comparison k (j q) ⟨y,hy.1⟩ ⟨z q,(hz q).1⟩).mp hi
    have hd := hw a y hu (ha.symm ▸ hy)
    rw [ha,hb,hv] at hd
    rw [corrected,correction,dite_eq_left hy]
    change _ + (w (j q) (z q) - _) = _
    rw [← hd]
    abel
  · intro K hK
    funext q
    have hk := hK (j q) (z q) (hz q)
    rw [corrected,correction,dite_eq_left (hz q),he q] at hk
    unfold H
    rw [← hk]
    abel

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
