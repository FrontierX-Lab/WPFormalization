import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalOppositeSides
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalSideNoncommute

/-! Translating an actual lifted chamber translates its whole wall and
conjugates its genuine stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_translate)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem translated_native_chamber_frontier_and_stabilizer
    (F : Finset (Classes.Primitive Δ)) (c : Classes.Primitive Δ) (γ g : Δ)
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hL : axisLift Δ c 1 ⊆ frontier (pieceDomain Δ F z))
    (hg : g ∈ pieceStabilizer Δ F z) :
    γ • z ∈ cutOpen Δ F ∧ axisLift Δ c γ ⊆ frontier (pieceDomain Δ F (γ • z)) ∧
    γ*g*γ⁻¹ ∈ pieceStabilizer Δ F (γ • z) := by
  let H : ℍ ≃ₜ ℍ := Homeomorph.smul γ
  have hz' := (cutOpen_invariant Δ F γ z).mpr hz
  have hDomain : H '' pieceDomain Δ F z = pieceDomain Δ F (γ • z) := by
    rw [← pieceDomain_closure_interior Δ F z hz,
      ← pieceDomain_closure_interior Δ F (γ • z) hz',H.image_closure,
      pieceDomain_interior_eq_component Δ F z hz,pieceDomain_interior_eq_component Δ F (γ • z) hz']
    exact congrArg closure (image_cutComponent Δ F γ z hz)
  have hWall : H '' axisLift Δ c 1 = axisLift Δ c γ := by
    change (fun x : ℍ => γ • x) '' axisLift Δ c 1 = _
    simp [axisLift]
  have hFront : H '' frontier (pieceDomain Δ F z) = frontier (pieceDomain Δ F (γ • z)) := by
    rw [H.image_frontier,hDomain]
  refine ⟨hz',?_ ,?_⟩
  · rw [← hWall,← hFront]
    exact image_mono hL
  · have hzC : z ∈ cutComponent Δ F z := mem_cutComponent Δ F z hz
    have hgC : g • z ∈ cutComponent Δ F z := by
      change (fun x : ℍ => g • x) '' cutComponent Δ F z = _ at hg
      rw [← hg]
      exact ⟨z,hzC,rfl⟩
    have hMoved : γ • (g • z) ∈ cutComponent Δ F (γ • z) := by
      rw [← image_cutComponent Δ F γ z hz]
      exact ⟨g • z,hgC,rfl⟩
    refine mem_pieceStabilizer_of_point Δ F _ _ _ (mem_cutComponent Δ F _ hz') ?_
    simpa only [mul_smul,inv_smul_smul] using hMoved

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem different_native_chambers_remain_different_under_translation
    (F : Finset (Classes.Primitive Δ)) (γ : Δ) (z w : ℍ)
    (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ F)
    (h : cutComponent Δ F z ≠ cutComponent Δ F w) :
    cutComponent Δ F (γ • z) ≠ cutComponent Δ F (γ • w) := by
  intro he
  apply h
  have hγ : Injective (fun x : ℍ => γ • x) := (isometry_smul ℍ (γ : SL(2, ℝ))).injective
  apply hγ.image_injective
  exact (image_cutComponent Δ F γ z hz).trans (he.trans (image_cutComponent Δ F γ w hw).symm)

omit [DiscreteTopology Δ] in
/-- The same primitive axis at its actual translated lift. -/
def nativeTranslatedPrimitiveAxis (γ : Δ) (u : PrimitiveAxis (DeckGroup Δ) univ) :
    PrimitiveAxis (DeckGroup Δ) univ where
  deck := (MulAut.conj (deckEquiv Δ γ)) u.deck
  axis t := γ • u.axis t
  isometry := (isometry_smul ℍ (γ : SL(2, ℝ))).comp u.isometry
  period := u.period
  period_pos := u.period_pos
  translates t := by
    let g := (deckEquiv Δ).symm u.deck
    have hDeck : (MulAut.conj (deckEquiv Δ γ)) u.deck = deckEquiv Δ (γ*g*γ⁻¹) := by
      change deckEquiv Δ γ*u.deck*(deckEquiv Δ γ)⁻¹ = _
      simp only [map_mul,map_inv,g,MulEquiv.apply_symm_apply]
    rw [hDeck,deckEquiv_apply]
    change ((γ*g*γ⁻¹ : Δ) : SL(2, ℝ)) • ((γ : SL(2, ℝ)) • u.axis t) =
      (γ : SL(2, ℝ)) • u.axis (t+u.period)
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,mul_smul,inv_smul_smul,
      primitive_axis_translate Δ u t]
  in_domain _ := mem_univ _
  primitive b m hm h := by
    let T := MulAut.conj (deckEquiv Δ γ)
    apply u.primitive (T.symm b) m hm
    apply T.injective
    simpa only [map_pow,MulEquiv.apply_symm_apply] using h

/-- Two representatives of the same actual primitive class have
whole lifted axes related by a deck element, with either orientation. -/
theorem native_same_class_axis_translate
    (a b : PrimitiveAxis (DeckGroup Δ) univ)
    (h : Classes.classOf Δ a = Classes.classOf Δ b) :
    ∃ d : Δ, (fun z : ℍ => d • z) '' range a.axis = range b.axis := by
  let g := (deckEquiv Δ).symm a.deck
  let k := (deckEquiv Δ).symm b.deck
  have hg (t : ℝ) : (g : SL(2,ℝ)) • a.axis t = a.axis (t+a.period) :=
    primitive_axis_translate Δ a t
  have hk (t : ℝ) : (k : SL(2,ℝ)) • b.axis t = b.axis (t+b.period) :=
    primitive_axis_translate Δ b t
  have hHyper := representedAxis_hyperbolic Δ b k ((deckEquiv Δ).apply_symm_apply b.deck).symm
  obtain ⟨c,hc | hc⟩ := (Classes.class_eq_iff Δ a b).mp h
  · let d := (deckEquiv Δ).symm c
    have he : k = d*g*d⁻¹ := by
      simpa only [d,g,k,map_mul,map_inv] using congrArg (deckEquiv Δ).symm hc
    have hC : (k : SL(2,ℝ)) = (d : SL(2,ℝ)) * (g : SL(2,ℝ)) * (d : SL(2,ℝ))⁻¹ :=
      congrArg Subtype.val he
    have hIso : Isometry (fun t => (d : SL(2,ℝ)) • a.axis t) := (isometry_smul ℍ _).comp a.isometry
    have hT (t : ℝ) : (k : SL(2,ℝ)) • ((d : SL(2,ℝ)) • a.axis t) =
        (d : SL(2,ℝ)) • a.axis (t+a.period) := by rw [hC,mul_smul,mul_smul,inv_smul_smul,hg]
    refine ⟨d,?_⟩
    rw [←range_comp]
    exact (WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq k hHyper _
      hIso a.period a.period_pos hT).trans
      (WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq k hHyper _
        b.isometry b.period b.period_pos hk).symm
  · let d := (deckEquiv Δ).symm c
    have he : k = d*g⁻¹*d⁻¹ := by
      simpa only [d,g,k,map_mul,map_inv] using congrArg (deckEquiv Δ).symm hc
    have hC : (k : SL(2,ℝ)) = (d : SL(2,ℝ)) * (g : SL(2,ℝ))⁻¹ * (d : SL(2,ℝ))⁻¹ :=
      congrArg Subtype.val he
    have hRev : Isometry (fun t : ℝ => a.axis (-t)) :=
      a.isometry.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have hIso : Isometry (fun t : ℝ => (d : SL(2,ℝ)) • a.axis (-t)) :=
      (isometry_smul ℍ _).comp hRev
    have hG := WP.Geometry.HyperbolicModel.Axial.Uniqueness.inverse_axis_translates g a.axis a.period hg
    have hT (t : ℝ) : (k : SL(2,ℝ)) • ((d : SL(2,ℝ)) • a.axis (-t)) =
        (d : SL(2,ℝ)) • a.axis (-(t+a.period)) := by
      rw [hC,mul_smul,mul_smul,inv_smul_smul,hG t]
    refine ⟨d,?_⟩
    rw [←WP.Geometry.HyperbolicModel.Axial.Uniqueness.Quotient.range_reverse a.axis,←range_comp]
    exact (WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq k hHyper _
      hIso a.period a.period_pos hT).trans
      (WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq k hHyper _
        b.isometry b.period b.period_pos hk).symm

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

theorem original_physical_wall_generator_of_translated_native_axis
    (a : PSLAxis Γ) (D : CutSides a) (u : PrimitiveAxis (DeckGroup l.group) univ)
    (γ : l.group) (hSame : (fun z : ℍ => γ • z) '' range u.axis = axisWall a) :
    let g := γ*((deckEquiv l.group).symm u.deck)*γ⁻¹
    l.equivalence g = a.deck ∨ l.equivalence g = a.deck⁻¹ := by
  let v := nativeTranslatedPrimitiveAxis l.group γ u
  have hRange : range v.axis = axisWall a := by
    change range ((fun z : ℍ => γ • z) ∘ u.axis) = _
    rw [range_comp]
    exact hSame
  have hDeck : (deckEquiv l.group).symm v.deck = γ*((deckEquiv l.group).symm u.deck)*γ⁻¹ := by
    apply (deckEquiv l.group).injective
    simp only [MulEquiv.apply_symm_apply,map_mul,map_inv]
    rfl
  simpa only [hDeck] using original_physical_wall_generator_of_native_axis Γ l a D v hRange

/-- Reducedness at the literal native cuff is noncommutation for any
selected translated lift of the same original physical PSL waist. -/
theorem original_translated_physical_axis_not_commute_of_native_noncuff_power
    (a : PSLAxis Γ) (D : CutSides a) (u : PrimitiveAxis (DeckGroup l.group) univ)
    (γ y : l.group) (hSame : (fun z : ℍ => γ • z) '' range u.axis = axisWall a)
    (hy : y ∉ Subgroup.zpowers ((deckEquiv l.group).symm u.deck)) :
    ¬ Commute a.deck (l.equivalence (γ*y*γ⁻¹)) := by
  let v := nativeTranslatedPrimitiveAxis l.group γ u
  have hRange : range v.axis = axisWall a := by
    change range ((fun z : ℍ => γ • z) ∘ u.axis) = _
    rw [range_comp]
    exact hSame
  have hDeck : (deckEquiv l.group).symm v.deck = γ*((deckEquiv l.group).symm u.deck)*γ⁻¹ := by
    apply (deckEquiv l.group).injective
    simp only [MulEquiv.apply_symm_apply,map_mul,map_inv]
    rfl
  apply original_physical_axis_not_commute_of_native_noncuff_power Γ l a D v hRange
  intro h
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp h
  apply hy
  refine Subgroup.mem_zpowers_iff.mpr ⟨m,?_⟩
  apply (MulAut.conj γ).injective
  rw [map_zpow,show (MulAut.conj γ) ((deckEquiv l.group).symm u.deck) = _ from hDeck.symm,hm]
  rfl

#print axioms native_same_class_axis_translate
#print axioms translated_native_chamber_frontier_and_stabilizer
#print axioms different_native_chambers_remain_different_under_translation
#print axioms original_physical_wall_generator_of_translated_native_axis
#print axioms original_translated_physical_axis_not_commute_of_native_noncuff_power

end WP.V5.BoundaryRelabelProposal
