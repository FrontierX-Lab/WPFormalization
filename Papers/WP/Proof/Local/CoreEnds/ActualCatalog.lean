import Papers.WP.Proof.Local.RankTwo.ActualCoreTopology
import Papers.WP.Proof.Local.CoreEnds.Definitions
import Papers.WP.Proof.Local.CoreSL.AxisToPSL
import Papers.WP.Proof.Local.ParabolicCut.Nonaxial
import Papers.WP.Proof.Geometry.ParabolicThinCoverage

/-! An exhaustive geometric peripheral catalogue of the same finitely
generated convex core, incorporating both boundary axes and cusp classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Topology Classical

namespace WP.V5.Local.CoreEnds

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.RankTwo WP.V5.Stage1 WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge Axial.Periods Axial.PrimitiveRoots
open WP.Geometry.HyperbolicCusps

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
local instance : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree _ Γ.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
local notation "C" => CoreCover.coreDomain (Deck Γ)

def boundaryEnd (i : BoundaryPrimitiveClass l.group C) : CoreEnd Γ :=
  .funnel (CoreSL.axisToPSL Γ l (Classes.representative l.group i.val)) (by
    intro x hx
    have hp : OrbitSurface.projection l.group x ∈ frontier (imageDomain l.group C) :=
      i.property ⟨x, hx, rfl⟩
    change x ∈ OrbitSurface.projection l.group ⁻¹' frontier (imageDomain l.group C) at hp
    rwa [preimage_frontier l.group C (FGCore.core_invariant (Deck Γ) l)] at hp)

def parabolicEnd (i : ParabolicCuspClass l.group) : CoreEnd Γ := by
  let a := cuspClassPrimitive l.group i
  refine .cusp (l.equivalence a.val) ?_ ?_ ?_
  · intro h
    exact a.property.1 (l.equivalence.injective (by simpa only [map_one] using h))
  · intro h
    rw [← l.projects] at h
    have hgt := (isAxial_mk_iff (a.val : SL(2, ℝ))).mp h
    linarith [a.property.2.1]
  · intro b n hn h
    apply a.property.2.2 (l.equivalence.symm b) n hn
    apply l.equivalence.injective
    simpa only [map_pow, MulEquiv.apply_symm_apply] using h

theorem conj_power_or_inv {G : Type} [Group G] (a b c : G)
    (h : a = c * b * c⁻¹ ∨ a = c * b⁻¹ * c⁻¹) (n : ℤ) :
    ∃ m : ℤ, a ^ n = c * b ^ m * c⁻¹ := by
  rcases h with h | h
  · exact ⟨n, by rw [h, ← MulAut.conj_apply c b, ← map_zpow, MulAut.conj_apply]⟩
  · refine ⟨-n, ?_⟩
    rw [h, ← MulAut.conj_apply c b⁻¹, ← map_zpow, MulAut.conj_apply, inv_zpow, zpow_neg]

theorem boundary_end_covers (g : Deck Γ) (hAx : IsAxial (g : PSL2))
    (hFr : axisSet (g : PSL2) ⊆ frontier C) :
    ∃ (i : BoundaryPrimitiveClass l.group C) (b : Deck Γ) (n : ℤ),
      g = b * (boundaryEnd Γ l i).generator ^ n * b⁻¹ := by
  let a := l.equivalence.symm g
  have hA : 2 < |Matrix.trace (a : SL(2, ℝ)).val| := by
    apply (isAxial_mk_iff _).mp
    rwa [l.projects, MulEquiv.apply_symm_apply]
  obtain ⟨p, k, hk, hPrim, hp, hroot, _⟩ := exists_primitive_root l.group a hA
  let r := primitiveAxis l.group p hp hPrim
  have hShift (t : ℝ) : (g : PSL2) • r.axis t = r.axis (t + (k : ℝ) * r.period) := by
    rw [← show l.equivalence a = g from l.equivalence.apply_symm_apply g,
      CoherentLift.lift_action, hroot, ← zpow_natCast, Subgroup.coe_zpow]
    have hs := zpow_smul_axis p r.axis r.period
      (fun x => r.translates x) (k : ℤ) t
    simpa only [Int.cast_natCast] using hs
  have hrange : range r.axis = axisSet (g : PSL2) :=
    (axisSet_eq_range _ r.axis r.isometry _
      (mul_pos (Nat.cast_pos.mpr hk) r.period_pos) hShift).symm
  have hTrace : Classes.trace l.group (Classes.classOf l.group r) ⊆
      frontier (imageDomain l.group C) := by
    rw [Classes.trace_classOf]
    rintro _ ⟨x, hx, rfl⟩
    rw [← mem_preimage, preimage_frontier l.group C (FGCore.core_invariant (Deck Γ) l)]
    exact hFr (hrange ▸ hx)
  let i : BoundaryPrimitiveClass l.group C := ⟨Classes.classOf l.group r, hTrace⟩
  have hClass := (Classes.class_eq_iff l.group (Classes.representative l.group i.val) r).mp
    (Classes.class_representative l.group i.val)
  obtain ⟨u, hu⟩ := hClass
  let b := CoreSL.axisDeckEquiv Γ l u
  have hConj : l.equivalence p = b * (boundaryEnd Γ l i).generator * b⁻¹ ∨
      l.equivalence p = b * (boundaryEnd Γ l i).generator⁻¹ * b⁻¹ := by
    rcases hu with hu | hu
    · left
      simpa only [b, boundaryEnd, CoreEnd.generator, CoreSL.axisToPSL, CoreSL.axisDeckEquiv,
        r, primitiveAxis, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, map_mul, map_inv]
        using congrArg (CoreSL.axisDeckEquiv Γ l) hu
    · right
      simpa only [b, boundaryEnd, CoreEnd.generator, CoreSL.axisToPSL, CoreSL.axisDeckEquiv,
        r, primitiveAxis, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, map_mul, map_inv]
        using congrArg (CoreSL.axisDeckEquiv Γ l) hu
  obtain ⟨n, hn⟩ := conj_power_or_inv _ _ b hConj (k : ℤ)
  refine ⟨i, b, n, ?_⟩
  rw [← hn, zpow_natCast, ← map_pow, ← hroot]
  exact (l.equivalence.apply_symm_apply g).symm

theorem parabolic_end_covers (g : Deck Γ) (hne : g ≠ 1) (hnax : ¬IsAxial (g : PSL2)) :
    ∃ (i : ParabolicCuspClass l.group) (b : Deck Γ) (n : ℤ),
      g = b * (parabolicEnd Γ l i).generator ^ n * b⁻¹ := by
  let a := l.equivalence.symm g
  have hAL : (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) = (g : PSL2) := by
    rw [l.projects, MulEquiv.apply_symm_apply]
  have ht : |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
    apply le_antisymm _ (ParabolicCut.nonidentity_trace_ge_two Γ g hne a hAL)
    by_contra! h
    exact hnax (hAL ▸ (isAxial_mk_iff (a : SL(2, ℝ))).mpr h)
  have hane : a ≠ 1 := by
    intro h
    change l.equivalence.symm g = 1 at h
    exact hne (by simpa only [map_one, MulEquiv.apply_symm_apply] using congrArg l.equivalence h)
  obtain ⟨_P, p, _q, k, _, _hk, _hForm, _hpAct, hpTrace, hpPrim, hroot, _hst⟩ :=
    exists_actual_parabolic_cusp_frame l.group a hane ht
  let r : primitiveParabolics l.group :=
    ⟨p, by
      refine ⟨?_, hpTrace, hpPrim⟩
      intro h
      exact hane (by simpa only [h, one_pow] using hroot)⟩
  let i : ParabolicCuspClass l.group := Quotient.mk _ r
  let d := cuspClassPrimitive l.group i
  have he : (Quotient.mk (parabolicCuspSetoid l.group) d : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) r := Quotient.out_eq i
  obtain ⟨u, hu⟩ := (parabolicCuspClass_eq_iff l.group d r).mp he
  let b := l.equivalence u
  have hConj : l.equivalence p = b * (parabolicEnd Γ l i).generator * b⁻¹ ∨
      l.equivalence p = b * (parabolicEnd Γ l i).generator⁻¹ * b⁻¹ := by
    rcases hu with hu | hu
    · left
      have h := congrArg l.equivalence hu
      simpa only [r, d, b, parabolicEnd, CoreEnd.generator, map_mul, map_inv] using h
    · right
      have h := congrArg l.equivalence hu
      simpa only [r, d, b, parabolicEnd, CoreEnd.generator, map_mul, map_inv] using h
  obtain ⟨n, hn⟩ := conj_power_or_inv _ _ b hConj (k : ℤ)
  refine ⟨i, b, n, ?_⟩
  rw [← hn, zpow_natCast, ← map_pow, ← hroot]
  exact (l.equivalence.apply_symm_apply g).symm

/-- Both physical end classes exhaust all genuine peripheral elements in
the same original group. No oriented boundary-H1 calculation is used. -/
theorem actual_geometric_end_catalog (hfg : (Deck Γ).FG) (hnc : ¬IsCyclic (Deck Γ)) :
    let B := CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l hfg hnc
    Nonempty (CoreEndCatalog Γ (B.cusps + B.boundaries)) := by
  let hInv := FGCore.core_invariant (Deck Γ) l
  let hClosed := CoreCover.coreDomain_closed (Deck Γ)
  let hConv := CoreCover.coreDomain_convex (Deck Γ)
  let hG := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let o := hG.1.choose
  let ho := hG.1.choose_spec
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc
  let B := CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l hfg hnc
  let E := wallEvenSL l.group C o ho
  let : DiscreteTopology E := wallEvenSL_discrete l.group C hInv hClosed hConv hG.2.1 o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free l.group C hInv hClosed hConv hG.2.1 o ho
  let F := CoreDoubleSeam.seamClasses l.group C hInv hClosed hConv hG.2.1 o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen l.group C hInv hClosed hConv hG.2.1 o ho hB ho
  let hD := CoreCatalogue.even_finite_area l.group C hInv hClosed hConv hG.2.1 o ho hG.2.2.1
  let W := BoundaryPrimitiveClass l.group C
  let P := ParabolicCuspClass l.group
  let eW := CompactCoreBoundary.boundaryComponentsEquivPrimitive_of_boundaryCompact
    l.group C hInv hClosed hG.2.1 hB
  let : Finite (ConnectedComponents (boundary l.group C)) :=
    CompactCoreBoundary.finite_boundary_components_of_boundaryCompact
      l.group C hInv hClosed hG.2.1 hB
  let : Finite W := Finite.of_equiv _ eW
  let : Finite P := by
    have hFin := FiniteCut.finite_finiteCutCuspClasses E F o hO hD
    rwa [CoreDoubleSeam.pieceGroup_eq l.group C hInv hClosed hConv hG.2.1 o ho hB] at hFin
  have hCusps : B.cusps = Nat.card P :=
    CoreDoubleSeam.borderedGeometry_cusps l.group C hInv hClosed hConv hG.2.1 o ho hB hG.2.2.1
  have hBoundaries : B.boundaries = Nat.card (ConnectedComponents (boundary l.group C)) :=
    CoreDoubleSeam.borderedGeometry_boundaries l.group C hInv hClosed hConv hG.2.1 o ho hB hG.2.2.1
  have hCard : Nat.card (P ⊕ W) = B.cusps + B.boundaries := by
    rw [Nat.card_sum, ← Nat.card_congr eW, hCusps, hBoundaries]
  let : Fintype (P ⊕ W) := Fintype.ofFinite _
  let e : Fin (B.cusps + B.boundaries) ≃ P ⊕ W :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hCard)).symm
  let ends (i : Fin (B.cusps + B.boundaries)) := Sum.elim (parabolicEnd Γ l) (boundaryEnd Γ l) (e i)
  refine ⟨⟨ends, ?_⟩⟩
  intro g h
  rcases h with ⟨hAx, hFr⟩ | ⟨hne, hnax⟩
  · obtain ⟨i, b, n, h⟩ := boundary_end_covers Γ l g hAx hFr
    refine ⟨e.symm (.inr i), b, n, ?_⟩
    simpa only [ends, e.apply_symm_apply, Sum.elim_inr] using h
  · obtain ⟨i, b, n, h⟩ := parabolic_end_covers Γ l g hne hnax
    refine ⟨e.symm (.inl i), b, n, ?_⟩
    simpa only [ends, e.apply_symm_apply, Sum.elim_inl] using h

/-- The actual two-generator cover has a physical three-end or one-end
catalogue. The catalogue uses the inherited lift of the original group. -/
theorem actual_two_generator_geometric_end_catalog (l : SL2Lift (Deck Γ))
    (a b : Deck Γ) (hn : ¬Commute a b) :
    let L := twoGeneratorSurface Γ a b
    Nonempty (CoreEndCatalog L 3) ∨ Nonempty (CoreEndCatalog L 1) := by
  let L := twoGeneratorSurface Γ a b
  let m := CoherentLift.restrictLift l (Deck L) (twoGenerator_le Γ a b)
  let aa := leftGenerator Γ a b
  let bb := rightGenerator Γ a b
  have hfg : (Deck L).FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_iff.mpr ⟨{aa, bb}, generators_generate Γ a b, (Set.finite_singleton bb).insert aa⟩)
  have hnc : ¬IsCyclic (Deck L) := by
    intro h
    let : IsCyclic (Deck L) := h
    exact generators_noncommute Γ a b hn (mul_comm' aa bb)
  let B := CoreDoubleSeam.coreBorderedGeometry (Deck L) m hfg hnc
  obtain ⟨_, _, _, _, hType⟩ := actual_two_generator_core_topological_type Γ l a b hn
  have hCount : B.cusps + B.boundaries = 3 ∨ B.cusps + B.boundaries = 1 := hType.imp And.right And.right
  have hCatalog : Nonempty (CoreEndCatalog L (B.cusps + B.boundaries)) :=
    actual_geometric_end_catalog L m hfg hnc
  rcases hCount with h | h
  · exact Or.inl (h ▸ hCatalog)
  · exact Or.inr (h ▸ hCatalog)

end WP.V5.Local.CoreEnds
