import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOriginalMixedDoubleCompletion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMixedCofiniteWaistRefinement
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedWaistRefinedShores
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRefinedMixedSelectedWaistAction

/-! Every actual original mixed point admits the exact original physical
single-waist deformations in its own marked holonomy slice. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut Axial
open WP.Geometry.HyperbolicCusps

private theorem original_normalized_frame_is_actual_axis (Q : SL(2, ℝ)) {t : ℝ} (ht : 0 < t) :
    axisSet (physicalAxisTranslation Q t) = range (conjugateAxis Q) := by
  apply axisSet_eq_range _ _ (isometry_conjugateAxis Q) _ ht
  intro x
  change (Q * diagonal t * Q⁻¹) • (Q • axis x) = Q • axis (x+t)
  simp only [mul_smul,inv_smul_smul,diagonal_axis]

set_option maxHeartbeats 4200000 in
-- Keep both literal reference shores and their transported deck words.
/-- The physical even double contains the original reference waist with both
original sides, the exact old stable letter and the original physical deck. -/
theorem actual_original_mixed_waist_has_cofinite_refinement
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation P L) (a : PSLAxis R.val) (D : CutSides a)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (m n₀ : ℕ) (cut : Fin m → PSLAxis Γ.val) (p : PSLAxis Γ.val)
        (_ : OrbitSurface.area l.group univ ≠ ⊤) (_ : Fin n₀ ≃ ParabolicCuspClass l.group)
        (_ : IsSimpleCut Γ.val (Fin.snoc cut p)) (c : Vertex Γ.val cut),
        let C := Fin.snoc cut p
        ∃ (u v : Vertex Γ.val C) (f : Deck R.val →* Deck Γ.val),
          rho.val.hom.range = Deck (componentSurface Γ.val cut c) ∧
          u ≠ v ∧ range p.axis ⊆ frontier (componentRegion Γ.val C u) ∧
          range p.axis ⊆ frontier (componentRegion Γ.val C v) ∧
          (∀ d, (f d : PSL2) = rho.val.hom d) ∧
          (∀ d : FN.componentStabilizer a D.left,
            f d.val ∈ CutTree.componentStabilizer Γ.val C u) ∧
          (∀ d : FN.componentStabilizer a D.right,
            f d.val ∈ CutTree.componentStabilizer Γ.val C v) ∧
          (IsSeparatingCut D → ∀ d : Deck Γ.val, d • u ≠ v) ∧
          (∀ S₁ : NonseparatingSides D, f S₁.stableLetter • u = v) ∧
          (p.deck : PSL2) = rho.val.hom a.deck := by
  obtain ⟨Γ,l,hDisc,hFree,m,n₀,κ,hi,hs,hd,hf,β,z,hz,hGroup⟩ :=
    actual_original_mixed_has_exact_cofinite_double_chamber P rho
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  have hOne : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by ext d; simp
  have hInitial : Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
      (Deck (BorderedWP.markedImage rho)).map (MulAut.conj (1 : PSL2)).toMonoidHom := by
    rwa [hOne,Subgroup.map_id]
  obtain ⟨cut,c,p,_,_,hG,hIn,hWord,hSimple⟩ :=
    original_mixed_reference_cuff_refines_same_cofinite_parent_cut_of_peripheral
      P rho Γ l κ hs hd z hz 1 hInitial a ha
  rw [hOne,Subgroup.map_id] at hG
  simp only [one_mul,inv_one,mul_one] at hWord
  have hActual : rho.val.hom.range = Deck (componentSurface Γ.val cut c) := hG.symm
  let Δ := componentSurface Γ.val cut c
  let f := (markedReferenceDeckEquiv rho).trans (MulEquiv.subgroupCongr hActual)
  let incl : Deck Δ →* Deck Γ.val := Subgroup.inclusion (subgroupPSL_le Γ.val (componentStabilizer Γ.val cut c))
  let fΓ := incl.comp f.toMonoidHom
  have hBase (d : Deck R.val) : (fΓ d : PSL2) = rho.val.hom d := rfl
  have hfP : incl (f a.deck) = p.deck := Subtype.ext hWord.symm
  let b : PSLAxis Δ := {
    deck := f a.deck
    axis := p.axis
    isometry := p.isometry
    period := p.period
    period_pos := p.period_pos
    translates := fun t => by
      change (incl (f a.deck) : PSL2) • p.axis t = _
      rw [hfP,p.translates]
    primitive := fun h k hk he => by
      apply p.primitive (incl h) k hk
      rw [←map_pow,he,hfP] }
  have hB : InjOn (projection Δ ∘ b.axis) (Ico 0 b.period) := by
    intro s hs t ht he
    have hSimple' := hSimple.1 (Fin.last m)
    rw [Fin.snoc_last] at hSimple'
    apply hSimple' hs ht
    obtain ⟨d,hd⟩ := (projection_eq_iff Δ (b.axis s) (b.axis t)).mp he
    exact (projection_eq_iff Γ.val (b.axis s) (b.axis t)).mpr ⟨incl d,hd⟩
  obtain ⟨F,hF,hAct⟩ := rho.property.marking
  obtain ⟨u,v,hne,huC,hvC,hU,hV,hL,hR,hOrbit⟩ :=
    original_geometric_single_waist_refines_exact_shore_decks_in_coarse_chamber Γ.val cut c a D b p f
      ha hB rfl rfl hIn F hF hAct
  let C₁ : Fin (m+1) → PSLAxis Γ.val := Fin.snoc cut p
  have hAmbientLeft (x : FN.componentStabilizer a D.left) :
      fΓ x.val ∈ CutTree.componentStabilizer Γ.val C₁ u := by
    obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp ((hL x.val).mpr x.property)
    exact (Subtype.ext he : d = fΓ x.val) ▸ hd
  have hAmbientRight (x : FN.componentStabilizer a D.right) :
      fΓ x.val ∈ CutTree.componentStabilizer Γ.val C₁ v := by
    obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp ((hR x.val).mpr x.property)
    exact (Subtype.ext he : d = fΓ x.val) ▸ hd
  have hStable (S₁ : NonseparatingSides D) : fΓ S₁.stableLetter • u = v := by
    change componentAction Γ.val C₁ (fΓ S₁.stableLetter) u = v
    apply componentRegion_injective Γ.val C₁
    rw [componentRegion_move]
    exact (hOrbit S₁.stableLetter).mpr S₁.sideImage
  have hSeparate (hSep : IsSeparatingCut D) (d : Deck Γ.val) : d • u ≠ v := by
    intro he
    change componentAction Γ.val C₁ d u = v at he
    obtain ⟨x,hx⟩ := componentRegion_nonempty Γ.val C₁ u
    have hx' : (d : PSL2) • x ∈ componentRegion Γ.val C₁ v := by
      rw [←he,componentRegion_move]
      exact mem_image_of_mem _ hx
    have hd := mem_componentStabilizer_of_point Γ.val cut c d x (huC hx) (hvC hx')
    let d₁ : Deck Δ := ⟨d,Subgroup.mem_map.mpr ⟨d,hd,rfl⟩⟩
    let e := f.symm d₁
    have he' : (f e : PSL2) = (d : PSL2) := congrArg Subtype.val (f.apply_symm_apply d₁)
    apply hSep e
    apply (hOrbit e).mp
    rw [he',←componentRegion_move,he]
  exact ⟨Γ,l,hDisc,hFree,m,n₀,cut,p,hf,β,hSimple,c,u,v,fΓ,hActual,hne,hU,hV,
    hBase,hAmbientLeft,hAmbientRight,hSeparate,hStable,hWord⟩

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)

/-- Every actual original mixed point admits dividing and HNN physical
twists wherever the corresponding original reference cut permits them. -/
theorem actual_original_mixed_waist_has_exact_physical_twists_native
    {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation (W₀.typeData g n st).referencePeripheral L)
    (a : PSLAxis (W₀.typeData g n st).reference.val) (D : CutSides a)
    (ha : InjOn (projection (W₀.typeData g n st).reference.val ∘ a.axis) (Ico 0 a.period))
    (P₀ : SL(2, ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀) (t : ℝ) :
    (IsSeparatingCut D →
      ∃ tau : BorderedWP.MarkedRepresentation (W₀.typeData g n st).referencePeripheral L,
      SeparatingTwistRelation D rho.val tau.val P₀ t) ∧
    ∀ S₁ : NonseparatingSides D,
      ∃ tau : BorderedWP.MarkedRepresentation (W₀.typeData g n st).referencePeripheral L,
      NonseparatingTwistRelation S₁ rho.val tau.val P₀ t := by
  let S := W₀.typeData g n st
  obtain ⟨Γ,l,hDisc,hFree,m,n₀,cut,p,hf,β,hSimple,c,u,v,fΓ,hActual,hne,hU,hV,
    hBase,hAmbientLeft,hAmbientRight,hSeparate,hStable,hWord⟩ :=
      actual_original_mixed_waist_has_cofinite_refinement S.referencePeripheral rho a D ha
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  have hFrame : range p.axis = range (conjugateAxis P₀) := by
    rw [←axisSet_eq_range _ _ p.isometry _ p.period_pos p.translates,hWord,hNorm.2]
    exact original_normalized_frame_is_actual_axis P₀ hNorm.1
  exact original_refined_mixed_selected_waist_has_physical_twists W₀ Γ l cut p hf β rho D
    hSimple c hActual u v hne hU hV fΓ hBase hAmbientLeft hAmbientRight hSeparate hStable
    P₀ hNorm hFrame t

include J in
/-- Every actual original mixed point admits dividing and HNN physical
twists wherever the corresponding original reference cut permits them. -/
theorem actual_original_mixed_waist_has_exact_physical_twists
    {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation (W₀.typeData g n st).referencePeripheral L)
    (a : PSLAxis (W₀.typeData g n st).reference.val) (D : CutSides a)
    (ha : InjOn (projection (W₀.typeData g n st).reference.val ∘ a.axis) (Ico 0 a.period))
    (P₀ : SL(2, ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀) (t : ℝ) :
    (IsSeparatingCut D →
      ∃ tau : BorderedWP.MarkedRepresentation (W₀.typeData g n st).referencePeripheral L,
      SeparatingTwistRelation D rho.val tau.val P₀ t) ∧
    ∀ S₁ : NonseparatingSides D,
      ∃ tau : BorderedWP.MarkedRepresentation (W₀.typeData g n st).referencePeripheral L,
      NonseparatingTwistRelation S₁ rho.val tau.val P₀ t :=
  actual_original_mixed_waist_has_exact_physical_twists_native W₀ st rho a D ha P₀ hNorm t

#print axioms actual_original_mixed_waist_has_exact_physical_twists

end WP.V5.BoundaryRelabelProposal
