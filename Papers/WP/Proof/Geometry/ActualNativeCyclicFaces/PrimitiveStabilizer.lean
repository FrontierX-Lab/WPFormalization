import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CyclicImage
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A cyclic ACTUAL subgroup containing an original primitive hyperbolic
element is exactly that element's power subgroup. No smaller period is
introduced by selecting an arbitrary cyclic generator. -/
theorem cyclic_subgroup_containing_primitive_eq_zpowers
    (H : Subgroup Γ) [IsCyclic H] (δ : Γ) (hδmem : δ ∈ H)
    (hδ : 2 < |Matrix.trace (δ : SL(2,ℝ)).val|)
    (hprim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ) : H = Subgroup.zpowers δ := by
  let : CommGroup H := IsCyclic.commGroup
  apply le_antisymm
  · intro η hη
    have hcH : Commute (⟨η,hη⟩ : H) ⟨δ,hδmem⟩ := Commute.all _ _
    have hc : Commute η δ := by
      change η * δ = δ * η
      exact congrArg Subtype.val hcH.eq
    obtain ⟨n,hn⟩ := (commute_iff_zpow_of_primitive_root Γ δ δ hδ hprim 1
      (by norm_num) (by rw [pow_one]) η).mp hc
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,hn.symm⟩
  · exact Subgroup.zpowers_le.mpr hδmem

/-- The original raw primitive axis supplies its true matrix primitivity
and physical translation period; these are not added interface fields. -/
theorem cyclic_subgroup_containing_axis_eq_zpowers
    (H : Subgroup Γ) [IsCyclic H] (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hmem : (deckEquiv Γ).symm u.deck ∈ H) :
    H = Subgroup.zpowers ((deckEquiv Γ).symm u.deck) ∧
      translationLength (((deckEquiv Γ).symm u.deck : Γ) : SL(2,ℝ)) = u.period := by
  let δ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hhyper := representedAxis_hyperbolic Γ u δ hdeck
  have hprim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ := by
    intro η m hm he
    apply u.primitive (deckEquiv Γ η) m hm
    rw [←map_pow,he,←hdeck]
  exact ⟨cyclic_subgroup_containing_primitive_eq_zpowers Γ H δ hmem hhyper hprim,
    (representedAxis_period_eq Γ u δ hdeck).symm⟩

/-- If the whole physical primitive trace lies in the actual subregion,
its true deck lies in the stabilizer of the preimage component through its
OWN axis basepoint. The path is actually constructed on that axis. -/
theorem primitive_axis_deck_mem_connected_stabilizer
    (U : Set (OrbitSurface Γ)) [LocallyPathConnectedSpace U]
    (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hU : ∀ t : ℝ, OrbitSurface.projection Γ (u.axis t) ∈ U) :
    (deckEquiv Γ).symm u.deck ∈ MulAction.stabilizer Γ
      (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) (u.axis 0)) := by
  let δ := (deckEquiv Γ).symm u.deck
  have htrans (t : ℝ) : δ • u.axis t = u.axis (t + u.period) := by
    have h := u.translates t
    rw [show u.deck = deckEquiv Γ δ from ((deckEquiv Γ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at h
    exact h
  let F : Path (u.axis 0) (δ • u.axis 0) := {
    toFun := fun t => u.axis ((t:ℝ) * u.period)
    continuous_toFun := u.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)
    source' := by simp
    target' := by
      change u.axis (1 * u.period) = δ • u.axis 0
      simpa only [one_mul,zero_add] using (htrans 0).symm }
  rw [←subregionDeckGroup_eq_connected_stabilizer Γ U (u.axis 0) (hU 0)]
  exact (mem_subregionDeckGroup_iff_joinedIn Γ U (u.axis 0) (hU 0) δ).mpr
    ⟨F,fun t => hU _⟩

end WP.V5.Stage1.CyclicFaces
