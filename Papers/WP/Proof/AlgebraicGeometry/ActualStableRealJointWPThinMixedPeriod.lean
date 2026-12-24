import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedLabel

/-! Unit cusp spacing identifies a mixed pair of short labelled paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

variable {n : ℕ} {R : CofiniteSurfaceGroup} {Q : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation Q L)

local notation "Λ" => BorderedWP.markedImage ρ
local notation "Δ" => linearGroup Λ
local notation "C" => classicalLift (Deck Λ) (And.right (Subtype.property Λ))
local notation "SL₂" => SL(2, ℝ)

theorem period {a b d : Deck R.val} (ha : lift ρ a ∈ primitiveParabolics Δ)
    (hb : lift ρ b ∈ primitiveParabolics Δ) (hd : lift ρ d ∈ primitiveParabolics Δ)
    (h : short ρ (b * a)) (h' : short ρ (d * a))
    (hu : ∃ U : SL₂, Reads U (lift ρ a) (unipotent 1)) :
    ∃ c : Deck R.val, c * a * c⁻¹ = a ∧ c * d * c⁻¹ = b := by
  obtain ⟨U,hU⟩ := hu
  have hx := below ρ h
  have hy := below ρ h'
  rw [map_mul] at hx hy
  obtain ⟨v,hv,hw⟩ := one_period hU ha hb hd hx.1 hx.2 hy.1 hy.2
  obtain ⟨w,rfl⟩ := (lift ρ).surjective v
  refine ⟨w,?_,?_⟩
  · apply (lift ρ).injective
    rw [map_mul,map_mul,map_inv,hv]
  apply (lift ρ).injective
  rw [map_mul,map_mul,map_inv,hw]

theorem pair {a b d : Deck R.val} (ha : lift ρ a ∈ primitiveParabolics Δ)
    (hb : lift ρ b ∈ primitiveParabolics Δ) (hd : lift ρ d ∈ primitiveParabolics Δ)
    (h : short ρ (b * a)) (h' : short ρ (d * a)) : label a b = label a d := by
  symm
  apply label_eq.mpr
  rcases read_or_inverse ρ ha with hU|hU
  · obtain ⟨c,hc,hc'⟩ := period ρ ha hb hd h h' hU
    exact ⟨c,hc.symm,hc'.symm⟩
  obtain ⟨c,hc,hc'⟩ := period ρ (a := a⁻¹) (b := b⁻¹) (d := d⁻¹)
    (by rw [map_inv]; exact inv_pr ρ ha)
    (by rw [map_inv]; exact inv_pr ρ hb)
    (by rw [map_inv]; exact inv_pr ρ hd)
    (reverse_short ρ h) (reverse_short ρ h') (by rw [map_inv]; exact hU)
  refine ⟨c,?_,?_⟩
  · rw [← inv_inj,← hc]
    group
  rw [← inv_inj,← hc']
  group

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
