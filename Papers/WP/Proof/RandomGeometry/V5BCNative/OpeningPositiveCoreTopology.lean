import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveCuspCatalogue
import Papers.WP.Proof.Geometry.ActualCorePI1.Equivalence
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Actual
import Papers.WP.Proof.Topology.CoreGenerator.NativeHurewiczEuler

/-! The degree-one positive convex core inherits its finite-generator
bound from the literal free fold presentation and its actual covering. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.CuspOpening
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial.AxisClassification

private def toOppositeByInverse (G : Type) [Group G] : G ≃* Gᵐᵒᵖ where
  toFun g := MulOpposite.op g⁻¹
  invFun g := g.unop⁻¹
  left_inv g := inv_inv g
  right_inv g := MulOpposite.unop_injective (inv_inv g.unop)
  map_mul' x y := by
    change MulOpposite.op ((x*y)⁻¹) = MulOpposite.op (y⁻¹*x⁻¹)
    rw [mul_inv_rev]

private theorem generated_on_free_basis {α G : Type} [Fintype α] [Group G]
    (e : FreeGroup α ≃* G) :
    ∃ s : Finset G, Subgroup.closure (s : Set G) = ⊤ ∧ s.card ≤ Fintype.card α := by
  let s := Finset.univ.image (fun a : α => e (FreeGroup.of a))
  refine ⟨s,?_ ,Finset.card_image_le⟩
  apply top_unique
  intro x _
  obtain ⟨w,rfl⟩ := e.surjective x
  have hLe : Subgroup.closure (range (FreeGroup.of : α → FreeGroup α)) ≤
      (Subgroup.closure (s : Set G)).comap e.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    apply Subgroup.subset_closure
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  apply hLe
  rw [FreeGroup.closure_range_of]
  trivial

/-- The first Betti bound is applied to the actual compactly bordered
convex-core topology. The finite-seam doubled model has the exact same
closed domain and group. The genuine based-loop generators come from
the original free matrix group through its restricted covering. -/
private theorem negativeEuler_succ_le_fold_generators {α : Type} [Fintype α]
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (e : FreeGroup α ≃* Γ) :
    (CoreDoubleSeam.borderedGeometry Γ C hi hc hconv hgeo o ho hB hf).negativeEuler + 1 ≤
      Fintype.card α := by
  let Δ := wallEvenSL Γ C o ho
  let : DiscreteTopology Δ := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let F := CoreDoubleSeam.seamClasses Γ C hi hc hconv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB ho
  let hΔ := CoreCatalogue.even_finite_area Γ C hi hc hconv hgeo o ho hf
  let hS := CoreDoubleSeam.seamClasses_simple Γ C hi hc hconv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB
  let K := FiniteCut.pieceGroup Δ F o
  let Q := FiniteCut.pieceDomain Δ F o
  let hK := FiniteCut.pieceDomain_invariant Δ F o
  let hQ := FiniteCut.pieceDomain_geodesicallyConvex Δ F o
  let B := FiniteCut.OriginalBD.borderedGeometry Δ F o hO hΔ hS hD
  let x : Q := ⟨o,subset_closure (FiniteCut.mem_cutComponent Δ F o hO)⟩
  let : ContractibleSpace Q := CorePI1.domain_contractible Q hQ ⟨o,x.property⟩
  let : PathConnectedSpace B.surface.Point :=
    (restrictedProjection_openQuotient K Q hK).surjective.pathConnectedSpace
      (continuous_restrictedProjection K Q)
  let eK : FreeGroup α ≃* K := e.trans (MulEquiv.subgroupCongr
    (CoreDoubleSeam.pieceGroup_eq Γ C hi hc hconv hgeo o ho hB).symm)
  let p : B.surface.Point := restrictedProjection K Q x
  let eP : FreeGroup α ≃* FundamentalGroup B.surface.Point p :=
    (eK.trans (toOppositeByInverse K)).trans (CorePI1.fundamentalGroupEquiv K Q hK hQ x).symm
  obtain ⟨s,hs,hCard⟩ := generated_on_free_basis eP
  exact (CoreGenerator.native_negativeEuler_add_one_le_generators Δ F o hO hΔ hS hD p s hs).trans hCard

/-- The actual positive convex core has negative Euler plus one at most
the literal number of finite terminal folds, including the opened
target. No topological marking or cusp exhaustion is assumed. -/
theorem actual_opening_core_negativeEuler_add_one_le {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (hd : 0 ≤ d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
    let l := openingFoldCoherentLift R.geometry.atlas d hd
    let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
    let B := CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l
      (openingFoldSurfaceGroup_fg R d hd) (openingFoldSurfaceGroup_noncyclic R d hd)
    B.negativeEuler + 1 ≤ t.1.numLeaves+1 := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd
  let l := openingFoldCoherentLift R.geometry.atlas d hd
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  let hfg := openingFoldSurfaceGroup_fg R d hd
  let hnc := openingFoldSurfaceGroup_noncyclic R d hd
  let C := CoreCover.coreDomain (Deck Γ)
  let h := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let : Fintype (OpeningFoldIndex t) := Fintype.ofEquiv (Fin (t.1.numLeaves+1)) R.leafLabels
  let e : FreeGroup (OpeningFoldIndex t) ≃* l.group :=
    (MonoidHom.ofInjective (openingFoldHom_injective R.geometry.atlas hd)).trans l.equivalence.symm
  have hCard : Fintype.card (OpeningFoldIndex t) = t.1.numLeaves+1 := by
    rw [←Fintype.card_congr R.leafLabels,Fintype.card_fin]
  change (CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l hfg hnc).negativeEuler + 1 ≤ _
  rw [←hCard]
  exact negativeEuler_succ_le_fold_generators l.group C (FGCore.core_invariant (Deck Γ) l)
    (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ)) h.2.1
    h.1.choose h.1.choose_spec (CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc)
    h.2.2.1 e

/-- The same actual convex core has genus zero, exactly the retained
cusp count, and one boundary component. The upper bound comes from the
foliation-independent fundamental group calculation, and the lower
bounds use the actual retained classes and the actual target axis. -/
private theorem actual_positive_opening_core_topology_of_canonical_model
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    {d : ℝ} (hd : 0 < d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
    let B := CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l
      (openingFoldSurfaceGroup_fg R d hd.le) (openingFoldSurfaceGroup_noncyclic R d hd.le)
    B.genus = 0 ∧ B.cusps = t.val.1.numLeaves+1 ∧ B.boundaries = 1 ∧
      Finite (ParabolicCuspClass l.group) ∧
        Nat.card (ParabolicCuspClass l.group) = t.val.1.numLeaves+1 := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
  let l := openingFoldCoherentLift R.geometry.atlas d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let hfg := openingFoldSurfaceGroup_fg R d hd.le
  let hnc := openingFoldSurfaceGroup_noncyclic R d hd.le
  let C := CoreCover.coreDomain (Deck Γ)
  let hInv := FGCore.core_invariant (Deck Γ) l
  let hc := CoreCover.coreDomain_closed (Deck Γ)
  let hconv := CoreCover.coreDomain_convex (Deck Γ)
  let h := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let o := h.1.choose
  let ho := h.1.choose_spec
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc
  let B := CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l hfg hnc
  have hCusps : B.cusps = Nat.card (ParabolicCuspClass l.group) :=
    CoreDoubleSeam.borderedGeometry_cusps l.group C hInv hc hconv h.2.1 o ho hB h.2.2.1
  have hBoundaries : B.boundaries = Nat.card (ConnectedComponents (boundary l.group C)) :=
    CoreDoubleSeam.borderedGeometry_boundaries l.group C hInv hc hconv h.2.1 o ho hB h.2.2.1
  have hFinite : Finite (ParabolicCuspClass l.group) := by
    let Δ := wallEvenSL l.group C o ho
    let : DiscreteTopology Δ := wallEvenSL_discrete l.group C hInv hc hconv h.2.1 o ho
    let : IsCancelSMul Δ ℍ := wallEvenSL_free l.group C hInv hc hconv h.2.1 o ho
    let F := CoreDoubleSeam.seamClasses l.group C hInv hc hconv h.2.1 o ho hB
    let hO := CoreDoubleSeam.interior_subset_cutOpen l.group C hInv hc hconv h.2.1 o ho hB ho
    let hΔ := CoreCatalogue.even_finite_area l.group C hInv hc hconv h.2.1 o ho h.2.2.1
    have hFin := FiniteCut.finite_finiteCutCuspClasses Δ F o hO hΔ
    rwa [CoreDoubleSeam.pieceGroup_eq l.group C hInv hc hconv h.2.1 o ho hB] at hFin
  have hCLower : t.val.1.numLeaves+1 ≤ B.cusps := by
    rw [hCusps,←Nat.card_fin (t.val.1.numLeaves+1)]
    exact Nat.card_le_card_of_injective (actualOpeningRetainedCuspClass t R d hd.le)
      (actual_opening_retained_cusp_classes_injective t R d hd.le)
  have hBLower : 0 < B.boundaries := by
    rw [hBoundaries]
    let : Finite (ConnectedComponents (boundary l.group C)) :=
      CompactCoreBoundary.finite_boundary_components_of_boundaryCompact l.group C hInv hc h.2.1 hB
    have hAx := (isAxial_mk_iff (openingMatrix d)).mpr (openingMatrix_hyperbolic hd)
    obtain ⟨axis,ha,P,hP,hPer⟩ := hAx
    have hA : axis 0 ∈ axisSet (QuotientGroup.mk (openingMatrix d)) := by
      rw [axisSet_eq_range _ axis ha P hP hPer]
      exact ⟨0,rfl⟩
    let x : frontier C := ⟨axis 0,actual_opened_target_axis_on_convex_core_frontier R.geometry.atlas hd hA⟩
    let : Nonempty (ConnectedComponents (boundary l.group C)) :=
      ⟨(boundaryProjection l.group C hInv hc x : boundary l.group C)⟩
    exact Nat.card_pos
  have hRank : B.negativeEuler + 1 ≤ t.val.1.numLeaves+1 :=
    actual_opening_core_negativeEuler_add_one_le R d hd.le
  have hEuler := B.euler_eq
  have hg : B.genus = 0 := by omega
  have hCn : B.cusps = t.val.1.numLeaves+1 := by omega
  have hBoundary : B.boundaries = 1 := by omega
  exact ⟨hg,hCn,hBoundary,hFinite,hCusps.symm.trans hCn⟩

/-- The counts are for the actual positive finite fold and its physical core.
The bordered-model witnesses are produced on that very core, with equality
of the full quotient-surface record. -/
theorem actual_positive_opening_core_topology (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    {d : ℝ} (hd : 0 < d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
    let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
    let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
    let C := CoreCover.coreDomain (Deck Γ)
    let hInv := FGCore.core_invariant (Deck Γ) l
    let hc := CoreCover.coreDomain_closed (Deck Γ)
    let hconv := CoreCover.coreDomain_convex (Deck Γ)
    Nat.card (ConnectedComponents (boundary l.group C)) = 1 ∧
      Finite (ParabolicCuspClass l.group) ∧ Nat.card (ParabolicCuspClass l.group) = t.val.1.numLeaves+1 ∧
      ∃ (o : ℍ) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
        (hB : IsCompact (boundary l.group C))
        (hf : OrbitSurface.area l.group (imageDomain l.group C) ≠ ⊤),
        let B := CoreDoubleSeam.borderedGeometry l.group C hInv hc hconv hgeo o ho hB hf
        B.surface = quotientSurface l.group C hInv hc hconv ⟨o, ho⟩ hgeo hf ∧
          B.genus = 0 ∧ B.cusps = t.val.1.numLeaves+1 ∧ B.boundaries = 1 := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
  let l := openingFoldCoherentLift R.geometry.atlas d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  let hInv := FGCore.core_invariant (Deck Γ) l
  let hc := CoreCover.coreDomain_closed (Deck Γ)
  let hconv := CoreCover.coreDomain_convex (Deck Γ)
  let hfg := openingFoldSurfaceGroup_fg R d hd.le
  let hnc := openingFoldSurfaceGroup_noncyclic R d hd.le
  let h := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc
  let B := CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l hfg hnc
  have hCore := actual_positive_opening_core_topology_of_canonical_model t R hd
  dsimp only at hCore
  have hBoundary : B.boundaries = Nat.card (ConnectedComponents (boundary l.group C)) :=
    CoreDoubleSeam.borderedGeometry_boundaries l.group C hInv hc hconv h.2.1
      h.1.choose h.1.choose_spec hB h.2.2.1
  exact ⟨hBoundary.symm.trans hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2,
    h.1.choose, h.1.choose_spec, h.2.1, hB, h.2.2.1,
    CoreDoubleSeam.borderedGeometry_surface l.group C hInv hc hconv h.2.1
      h.1.choose h.1.choose_spec hB h.2.2.1,
    hCore.1, hCore.2.1, hCore.2.2.1⟩

end WP.V5.Brownian.BC.OpeningHead
