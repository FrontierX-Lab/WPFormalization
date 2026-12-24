import Papers.WP.Proof.Tight.JointCuspTransfer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedCoreInteriorCuff
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInternalChamberReferenceAxis
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInteriorCuffParent

/-! Actual child reference axes are precisely the parent axes inside
the chosen chamber, with their original deck words. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspEmbed
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.External WP.External.HyperbolicPacking WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CoreSL
open WP.V5.Local.CoreEndsDictionary WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels
open WP.V5.Local.BorderedSource WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.CosetUnfolding WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicMetric WP.V5.SignedWPPointGap

variable {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k : ℕ}
  {P : PeripheralSystem R.val (a + k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  (M : CoreMarking R Γ P Q B)

lemma axial (x : PSLAxis R.val) : IsAxial (M.equivalence x.deck : PSL2) := by
  have hx : IsAxial (x.deck : PSL2) := ⟨x.axis, x.isometry, x.period, x.period_pos, x.translates⟩
  have hn : (M.equivalence x.deck : PSL2) ≠ 1 := by
    intro he
    have hd := M.equivalence.injective ((Subtype.ext he).trans M.equivalence.map_one.symm)
    exact axial_ne_one hx (congrArg Subtype.val hd)
  by_contra h
  have hp := (parabolic_iff_not_axial_of_deck Γ _ (M.equivalence x.deck).property hn).mpr h
  obtain ⟨j, u, r, hr, he⟩ := (M.cusp_classification _).mp hp
  exact parabolic_not_axial ((P.complete _).mpr ⟨Fin.castAdd k j, u, r, hr, he⟩) hx

lemma simple (x : ActualSimpleOriginalCurve R.val) :
    ∃ y : ActualSimpleOriginalCurve Γ, y.val.deck = M.equivalence x.val.deck := by
  let X : Fin 1 → PSLAxis R.val := fun _ => x.val
  have hs : IsSimpleCut R.val X :=
    ⟨fun _ => x.property, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  obtain ⟨y, hy, hY⟩ := exists_geometrically_transported_simple_axes
    R.val Γ X hs M.equivalence M.plane M.equivariant (fun _ => axial M x.val)
  exact ⟨⟨y 0, hY.1 0⟩, hy 0⟩

lemma nonperipheral (x : PSLAxis R.val) (y : PSLAxis Γ)
    (hy : y.deck = M.equivalence x.deck) (i : Fin k) :
    ¬ pslConjugateOrInverse (B.axis i).deck y.deck := by
  intro h
  have ht := pslConjugateOrInverse_equivalence.trans (M.boundary_labels i) h
  rw [hy] at ht
  have hr := pslConjugateOrInverse_map M.equivalence.symm ht
  rw [M.equivalence.symm_apply_apply, M.equivalence.symm_apply_apply] at hr
  exact CuspUnique.no_axial P (Fin.natAdd a i) hr
    (pslConjugateOrInverse_equivalence.refl x.deck)
    ⟨x.axis, x.isometry, x.period, x.period_pos, x.translates⟩ (Commute.refl _)

local notation "C₀" => coreDomain (Deck Γ)

section Catalogue
include M
set_option maxHeartbeats 1500000 in
-- Transfer finite generation and compare the full primitive frontier catalogue.
lemma inside (y : PSLAxis Γ)
    (hi : ∀ i, ¬ pslConjugateOrInverse (B.axis i).deck y.deck) :
    range y.axis ⊆ interior (C₀) := by
  let l := classicalLift (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr
    (finite_area_finitelyGenerated R.val R.property.2)
  let _ : Group.FG (Deck Γ) :=
    Group.fg_of_surjective (show Surjective M.equivalence.toMonoidHom from M.equivalence.surjective)
  have hfg := (Group.fg_iff_subgroup_fg (Deck Γ)).mp inferInstance
  have hnc : ¬ IsCyclic (Deck Γ) := by
    intro h
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective M.equivalence.toMonoidHom M.equivalence.injective)
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  have hD : range y.axis ⊆ (C₀) := by
    rw [← axisSet_eq_range _ _ y.isometry _ y.period_pos y.translates]
    exact axisSet_subset_core (Deck Γ) y.deck y.deck.property
      ⟨y.axis, y.isometry, y.period, y.period_pos, y.translates⟩
  rcases original_geodesic_interior_or_frontier (C₀) (coreDomain_closed (Deck Γ))
      (convex_klein_image _ (coreDomain_convex _)) y.axis y.isometry hD with hI | hF
  · exact hI
  let c : BoundaryPrimitiveClass l.group (C₀) :=
    ⟨Classes.classOf l.group (axisToNative Γ l y), by
      rw [Classes.trace_classOf]
      rintro _ ⟨p, hp, rfl⟩
      rw [← mem_preimage, preimage_frontier l.group (C₀) (FGCore.core_invariant (Deck Γ) l)]
      exact hF hp⟩
  obtain ⟨j, hj⟩ := nativeBoundaryPrimitive_surjective Γ l B hGeo.2.1 c
  exact (hi j (CuspMinimum.native_eq Γ l (B.axis j) y (congrArg Subtype.val hj))).elim

end Catalogue

lemma interior_axis (x : ActualSimpleOriginalCurve R.val) :
    ∃ y : ActualSimpleOriginalCurve Γ,
      y.val.deck = M.equivalence x.val.deck ∧ range y.val.axis ⊆ interior (C₀) := by
  obtain ⟨y, hy⟩ := simple M x
  exact ⟨y, hy, inside M y.val (nonperipheral M x.val y.val hy)⟩

section Chamber

variable {Δ : SurfaceGroup} {r : ℕ} (u : Fin r → PSLAxis Δ) (v : Vertex Δ u)

local notation "T₀" => componentSurface Δ u v
local notation "K₀" => CutTree.componentStabilizer Δ u v
local notation "ι₀" => Subgroup.inclusion (subgroupPSL_le Δ (K₀))

lemma embedded {Q : PeripheralSystem (T₀) a} {B : BoundarySystem (T₀) k}
    (N : CoreMarking R (T₀) P Q B)
    (hc : componentRegion Δ u v = interior (coreDomain (Deck (T₀))))
    (x : ActualSimpleOriginalCurve R.val) :
    ∃ y : ActualSimpleOriginalCurve Δ,
      y.val.deck = (ι₀) (N.equivalence x.val.deck) ∧
      range y.val.axis ⊆ componentRegion Δ u v := by
  obtain ⟨w, hw, hW⟩ := interior_axis N x
  rw [← hc] at hW
  obtain ⟨b, hb, _, hd, hs⟩ :=
    actual_simple_chamber_axis_embeds_in_parent Δ u v w.val w.property hW
  exact ⟨⟨b, hs⟩, Subtype.ext (hd.trans (congrArg Subtype.val hw)),
    show range b.axis ⊆ _ from hb.symm ▸ hW⟩

lemma lives (y : ActualSimpleOriginalCurve Δ) (hy : range y.val.axis ⊆ componentRegion Δ u v) :
    y.val.deck ∈ (K₀) := by
  have hd : (y.val.deck : PSL2) • y.val.axis 0 ∈
      componentRegion Δ u (componentAction Δ u y.val.deck v) := by
    rw [componentRegion_move]
    exact mem_image_of_mem _ (hy (mem_range_self _))
  have h : (y.val.deck : PSL2) • y.val.axis 0 ∈ componentRegion Δ u v := by
    rw [y.val.translates]
    exact hy (mem_range_self _)
  exact (mem_componentStabilizer_iff Δ u v y.val.deck).mpr (hd.2.symm.trans h.2)

lemma recovered {Q : PeripheralSystem (T₀) a} {B : BoundarySystem (T₀) k}
    (N : CoreMarking R (T₀) P Q B)
    (hc : componentRegion Δ u v = interior (coreDomain (Deck (T₀))))
    (y : ActualSimpleOriginalCurve Δ) (hy : range y.val.axis ⊆ componentRegion Δ u v) :
    ∃ x : ActualSimpleOriginalCurve R.val, y.val.deck = (ι₀) (N.equivalence x.val.deck) := by
  let d : Deck (T₀) := ⟨y.val.deck.val, Subgroup.mem_map.mpr ⟨y.val.deck, lives u v y hy, rfl⟩⟩
  let b : PSLAxis (T₀) :=
    { deck := d
      axis := y.val.axis
      period := y.val.period
      isometry := y.val.isometry
      period_pos := y.val.period_pos
      translates := y.val.translates
      primitive := fun z m hm hz => y.val.primitive ((ι₀) z) m hm (by
        rw [← map_pow, hz]
        rfl) }
  have hs : InjOn (projection (T₀) ∘ b.axis) (Ico 0 b.period) := by
    intro s hs t ht he
    exact y.property hs ht (congrArg (subgroupCover Δ (K₀)) he)
  have hi : range b.axis ⊆ interior (coreDomain (Deck (T₀))) := hc ▸ hy
  obtain ⟨x, hx, hX⟩ := original_chamber_core_marking_pulls_back_simple_waist
    N b hs (original_core_interior_axis_is_nonperipheral B b hi)
  refine ⟨⟨x, hX⟩, ?_⟩
  change y.val.deck = (ι₀) (N.equivalence x.deck)
  rw [hx, N.equivalence.apply_symm_apply]
  rfl

end Chamber

end WP.V5.GenuineChildCut.CuspEmbed
end
