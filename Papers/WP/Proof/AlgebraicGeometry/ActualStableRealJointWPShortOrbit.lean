import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortLevel

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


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
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


theorem peripheral (i : Fin (n + 1)) (u : D₁)
    (h : pslConjugateOrInverse ((P₁).generator i) u) :
    L u ∈ primitiveParabolics (Δ) := by
  let p := (P₁).generator i
  have hp := (root_frame hr ρ i).1
  obtain ⟨t,ht⟩ := h
  have hf : ∃ v : Δ, L u = v * L p * v⁻¹ ∨ L u = v * (L p)⁻¹ * v⁻¹ := by
    refine ⟨L t,?_⟩
    rcases ht with rfl|rfl
    · left
      rw [map_mul,map_mul,map_inv]
    right
    rw [map_mul,map_mul,map_inv,map_inv]
  obtain ⟨v,hv|hv⟩ := hf
  · rw [hv]
    exact ⟨by simp [mul_inv_eq_one,hp.1,p],
      by rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Axial.trace_conjugate]
         exact hp.2.1,primitive_conjugate _ _ hp.2.2⟩
  rw [hv]
  refine ⟨by simp [mul_inv_eq_one,hp.1,p],?_,primitive_conjugate _ _ (primitive_inverse _ hp.2.2)⟩
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
    Axial.trace_conjugate,Axial.Uniqueness.trace_inv]
  exact hp.2.1

def Brief (u : D₁) : Prop :=
  0 < physicalLength (ρ.val.hom u) ∧ physicalLength (ρ.val.hom u) ≤ bound

theorem same_origin (i j : Fin (n + 1)) (b d : D₁)
    (hb : pslConjugateOrInverse ((P₁).generator j) b)
    (hd : pslConjugateOrInverse ((P₁).generator j) d)
    (hu : Brief hr ρ (b * (P₁).generator i)) (hv' : Brief hr ρ (d * (P₁).generator i)) :
    label ((P₁).generator i) b = label ((P₁).generator i) d := by
  obtain ⟨ha,U,hU⟩ := root_frame hr ρ i
  have hx := below hr ρ _ hu.1 hu.2
  have hy := below hr ρ _ hv'.1 hv'.2
  rw [map_mul] at hx hy
  obtain ⟨v,hv,hw⟩ := one_period hU ha (peripheral hr ρ j b hb) (peripheral hr ρ j d hd)
    hx.1 hx.2 hy.1 hy.2
  obtain ⟨w,rfl⟩ := (L).surjective v
  symm
  apply label_eq.mpr
  refine ⟨w,?_,?_⟩
  · apply (L).injective
    rw [map_mul,map_mul,map_inv,hv]
  apply (L).injective
  rw [map_mul,map_mul,map_inv,hw]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
