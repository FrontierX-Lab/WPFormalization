import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedInterior

/-! Primitivity on the common reference follows from its complete cusp chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups

namespace Mixed

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion Leading.Fixed.Trinion.Walk
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))

theorem origin_pair (t : Fin n) (a b : D₁)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b) :
    InteriorWord (S₁) (b * a) ∧ ∀ d : D₁, ∀ k : ℕ, 2 ≤ k → d ^ k ≠ b * a := by
  let ρ := sampleRepresentation (S₁)
  obtain ⟨Y,hY,hE⟩ := algebraizes h₁ ρ
  obtain ⟨i,z,hz,⟨e⟩⟩ := (Drop.source hr).covers (StableReal.atlas h₁) Y
  let y := (c₁).symm z
  have hy : c₁ y = z := (c₁).apply_symm_apply _
  let X := (domains h₁).curve i (c₁ y)
  have he : Nonempty (Y ⟶ X) := by
    unfold X
    rw [hy]
    exact ⟨e⟩
  let _ : Smooth X.prestable.projection := smooth_transfer he.some hY
  let f := Groupoid.inv he.some
  have hv : UniformizedBy h₁ X ρ := by
    refine ⟨(analyticTransport h₁ f).trans hE.choose,fun j => ?_⟩
    change hE.choose (Surface.transport h₁ f (Surface.marked h₁ j)) = _
    rw [Surface.transport_marked,hE.choose_spec]
  have hx : c₁ y ∈ (Drop.source hr i).coordinates.domain := by rw [hy]; exact hz
  exact deck_pair hr i hx t ρ hv a b ha hb

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
