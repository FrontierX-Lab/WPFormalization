import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalSide
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! A native factor outside the old lifted cyclic subgroup is also
noncommuting with the original physical PSL cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_translate)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

omit [DiscreteTopology l.group] in
private theorem native_axis_projective_wall_stabilizer
    (a : PSLAxis Γ) (u : PrimitiveAxis (DeckGroup l.group) univ)
    (hSame : range u.axis = axisWall a) :
    l.equivalence ((deckEquiv l.group).symm u.deck) ∈ wallStabilizer a := by
  let g := (deckEquiv l.group).symm u.deck
  have hTranslate (t : ℝ) : (l.equivalence g : PSL2) • u.axis t = u.axis (t+u.period) :=
    (lift_action (Deck Γ) l g _).trans (primitive_axis_translate l.group u t)
  change (l.equivalence g : PSL2) • axisWall a = axisWall a
  rw [← hSame]
  apply Subset.antisymm
  · rintro _ ⟨p,⟨t,rfl⟩,rfl⟩
    exact ⟨t+u.period,(hTranslate t).symm⟩
  · rintro _ ⟨t,rfl⟩
    refine ⟨u.axis (t-u.period),mem_range_self _,?_⟩
    change (l.equivalence g : PSL2) • u.axis (t-u.period) = u.axis t
    rw [hTranslate,sub_add_cancel]

/-- The two actual primitive generators of the same physical wall agree
up to orientation. -/
theorem original_physical_wall_generator_of_native_axis
    (a : PSLAxis Γ) (D : CutSides a) (u : PrimitiveAxis (DeckGroup l.group) univ)
    (hSame : range u.axis = axisWall a) :
    l.equivalence ((deckEquiv l.group).symm u.deck) = a.deck ∨
    l.equivalence ((deckEquiv l.group).symm u.deck) = a.deck⁻¹ := by
  let g := (deckEquiv l.group).symm u.deck
  have hg : l.equivalence g ∈ wallStabilizer a := native_axis_projective_wall_stabilizer Γ l a u hSame
  rw [D.edgeCyclic] at hg
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hPrim (v : Deck Γ) (m : ℕ) (hm : 2 ≤ m) (h : v^m = l.equivalence g) : False := by
    have h' := congrArg (fun w => deckEquiv l.group (l.equivalence.symm w)) h
    simp only [map_pow,MulEquiv.symm_apply_apply,g,MulEquiv.apply_symm_apply] at h'
    exact u.primitive _ _ hm h'
  have hOne : l.equivalence g ≠ 1 := by
    intro h
    have hT : (l.equivalence g : PSL2) • u.axis 0 = u.axis (0+u.period) :=
      (lift_action (Deck Γ) l g _).trans (primitive_axis_translate l.group u 0)
    rw [h,Subgroup.coe_one,one_smul,zero_add] at hT
    exact u.period_pos.ne' (u.isometry.injective hT).symm
  change l.equivalence g = a.deck ∨ l.equivalence g = a.deck⁻¹
  rcases z with m | m
  · have hzN : a.deck^m = l.equivalence g :=
      (zpow_natCast a.deck m).symm.trans (show a.deck^(m : ℤ) = l.equivalence g from hz)
    clear hz
    cases m with
    | zero => exact (hOne (by simpa only [pow_zero] using hzN.symm)).elim
    | succ m =>
      cases m with
      | zero => exact Or.inl (by simpa only [Nat.zero_add,pow_one] using hzN.symm)
      | succ m => exact (hPrim a.deck (m+2) (by omega) hzN).elim
  · rw [zpow_negSucc,← inv_pow] at hz
    cases m with
    | zero => exact Or.inr (by simpa only [Nat.zero_add,pow_one] using hz.symm)
    | succ m => exact (hPrim a.deck⁻¹ (m+2) (by omega) hz).elim

/-- Reducedness in the true SL covering implies reducedness for the same
physical PSL twist family. It uses the cyclic wall group of that actual
axis and the genuine primitive centralizer. -/
theorem original_physical_axis_not_commute_of_native_noncuff_power
    (a : PSLAxis Γ) (D : CutSides a) (u : PrimitiveAxis (DeckGroup l.group) univ)
    (hSame : range u.axis = axisWall a) (y : l.group)
    (hy : y ∉ Subgroup.zpowers ((deckEquiv l.group).symm u.deck)) :
    ¬ Commute a.deck (l.equivalence y) := by
  let g := (deckEquiv l.group).symm u.deck
  have hgWall := native_axis_projective_wall_stabilizer Γ l a u hSame
  rw [D.edgeCyclic] at hgWall
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hgWall
  intro h
  have hComm : Commute (l.equivalence y) (l.equivalence g) := by
    rw [← hk]
    exact h.symm.zpow_right k
  have hgD : u.deck = deckEquiv l.group g := ((deckEquiv l.group).apply_symm_apply u.deck).symm
  have hgAx := WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.representedAxis_hyperbolic l.group u g hgD
  have hgPrim (v : l.group) (m : ℕ) (hm : 2 ≤ m) (he : v ^ m = g) : False := by
    apply u.primitive (deckEquiv l.group v) m hm
    rw [← map_pow,he,← hgD]
  obtain ⟨m,hm⟩ := (commute_iff_zpow_of_primitive_root l.group g g hgAx hgPrim
    1 (by decide) (by simp) y).mp (Commute.of_map l.equivalence.injective hComm)
  exact hy (Subgroup.mem_zpowers_iff.mpr ⟨m,hm.symm⟩)

#print axioms original_physical_wall_generator_of_native_axis
#print axioms original_physical_axis_not_commute_of_native_noncuff_power

end WP.V5.BoundaryRelabelProposal
