import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafOriginalCutSides
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafPhysicalTraceSpeed

/-! On the actual original separating cut, the same observable reads
the physical Fenchel–Nielsen twist derivative, up to its side orientation. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.CoreMarking WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem bc_physicalAxisTranslation_neg (P : SL(2, ℝ)) (t : ℝ) :
    physicalAxisTranslation P (-t) = (physicalAxisTranslation P t)⁻¹ := by
  change q (P * diagonal (-t) * P⁻¹) = (q (P * diagonal t * P⁻¹))⁻¹
  rw [←diagonal_inv,←map_inv]
  congr 1
  group

private theorem bc_sep_trace_deriv_from_sides {T : CofiniteSurfaceGroup} {a : PSLAxis T.val}
    (S : CutSides a) (ρ : Representation T) (P : SL(2, ℝ))
    (u w : Deck T.val) (b : ℝ)
    (hD : HasDerivAt (fun t => bcPhysicalShiftedTrace
      (ρ.hom u * physicalAxisTranslation P t * ρ.hom w * (physicalAxisTranslation P t)⁻¹))
      (-b) 0)
    (hSides : (u ∈ FN.componentStabilizer a S.left ∧ w ∈ FN.componentStabilizer a S.right) ∨
      (u ∈ FN.componentStabilizer a S.right ∧ w ∈ FN.componentStabilizer a S.left)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ τ : ℝ → Representation T,
      (∀ t, SeparatingTwistRelation S ρ (τ t) P t) →
      HasDerivAt (fun t => bcPhysicalShiftedTrace ((τ t).hom (u*w))) (ε*b) 0 := by
  rcases hSides with ⟨hu,hw⟩ | ⟨hu,hw⟩
  · refine ⟨-1,Or.inr rfl,fun τ hTw => ?_⟩
    rw [neg_one_mul]
    apply hD.congr_of_eventuallyEq
    filter_upwards with t
    rw [map_mul,(hTw t).2.1 ⟨u,hu⟩,(hTw t).2.2 ⟨w,hw⟩]
    congr 1
    group
  · refine ⟨1,Or.inl rfl,fun τ hTw => ?_⟩
    rw [one_mul]
    let F (t : ℝ) := bcPhysicalShiftedTrace
      (ρ.hom u * physicalAxisTranslation P t * ρ.hom w * (physicalAxisTranslation P t)⁻¹)
    have hd : HasDerivAt F (-b) (- (0 : ℝ)) := by rw [neg_zero]; exact hD
    have hd' : HasDerivAt (fun t => F (-t)) b 0 := by
      have hNeg := (hasDerivAt_id (0 : ℝ)).neg
      have hh := hd.comp 0 hNeg
      simpa only [id_eq,Function.comp_def,neg_mul,mul_neg_one,neg_neg] using hh
    apply hd'.congr_of_eventuallyEq
    filter_upwards with t
    rw [map_mul,(hTw t).2.2 ⟨u,hu⟩,(hTw t).2.1 ⟨w,hw⟩]
    let A := physicalAxisTranslation P t
    have he : (A*ρ.hom u*A⁻¹) * ρ.hom w =
        A * (ρ.hom u*A⁻¹*ρ.hom w*A) * A⁻¹ := by group
    change bcPhysicalShiftedTrace ((A*ρ.hom u*A⁻¹) * ρ.hom w) = F (-t)
    rw [he,bc_physical_shifted_trace_conjugate]
    unfold F
    rw [bc_physicalAxisTranslation_neg,inv_inv]

set_option maxHeartbeats 750000 in
-- The FN reference deck is the actual original finite deck subgroup.
set_option backward.isDefEq.respectTransparency false in
/-- The original labelled two-leaf surface has an actual separating
reference cut whose physical FN translation differentiates the crossing
trace with absolute slope exactly the Brownian trace speed. -/
theorem exists_actual_bc_two_leaf_separating_twist_trace (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let T := actualBCTwoLeafCofinite p R
    let P₀ : PeripheralSystem T.val 4 := R.cusps.peripheral
    let i : Fin (pantsDimension 0 4) := ⟨0,by decide⟩
    let ρ : Representation T := ⟨(Deck T.val).subtype⟩
    let r : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let o : OpeningFoldIndex t := ⟨rootVertex (.inl t),by rfl⟩
    let w := actualFiniteLeafDeck D H r
    let u := actualFiniteLeafDeck D H o
    ∃ E : ReferencePants T P₀ 0, ∃ P : SL(2, ℝ),
      NormalizesImageAxis ρ (E.axis i).deck P ∧
      SeparatingPresentation.{0} (E.sides i) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ τ : ℝ → Representation T,
        (∀ s, SeparatingTwistRelation (E.sides i) ρ (τ s) P s) →
        HasDerivAt (fun s => bcPhysicalShiftedTrace ((τ s).hom (u*w)))
          (ε*bcTwoLeafAxialTraceSpeed p) 0 := by
  intro t D H T P₀ i ρ r o w u
  obtain ⟨E,hDeck,hSep,hSides⟩ := exists_actual_bc_two_leaf_original_cut_sides p hp R
  obtain ⟨Q,hQ,hSpeed⟩ := actual_bc_two_leaf_global_physical_crossing_trace_speed p hp D
  have hN : NormalizesImageAxis ρ (E.axis i).deck Q := by
    have hLength := (actual_bc_two_leaf_child_pair_physicalLength p hp D).2
    unfold NormalizesImageAxis
    rw [hDeck]
    exact ⟨hLength,hQ.symm⟩
  have hS : (u ∈ FN.componentStabilizer (E.axis i) (E.sides i).left ∧
      w ∈ FN.componentStabilizer (E.axis i) (E.sides i).right) ∨
    (u ∈ FN.componentStabilizer (E.axis i) (E.sides i).right ∧
      w ∈ FN.componentStabilizer (E.axis i) (E.sides i).left) := by
    rcases hSides with h | h
    · exact Or.inr ⟨h.2.2,h.2.1⟩
    · exact Or.inl ⟨h.2.2,h.2.1⟩
  exact ⟨E,Q,hN,hSep,bc_sep_trace_deriv_from_sides (E.sides i) ρ Q u w _ hSpeed hS⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
