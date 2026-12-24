import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpCut
import Papers.WP.Proof.Spectral.Supercritical.OriginalBranchArea.Native
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.SameImage

/-! The first collision in any selected family uses its original physical pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

universe u v w z
open Set
open scoped Classical UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut RegionCompletion
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.SourceBranchArea WP.V5.EndpointCuts

private theorem pants_leaf_planar_side_of_star {n k : ℕ} (D : MulticurveCutData n k)
    (hD : D.ConnectedWithin Finset.univ)
    (leaf : Fin k → Fin D.components) (hL : ∀ i, PantsLeafData D i (leaf i))
    (i : Fin k) : D.PlanarSide i (D.cuspSet {leaf i}) := by
  classical
  let root := pantsLeafRoot D leaf i
  let rest := Finset.univ \ {leaf i}
  have hroot : root ∈ rest := by
    simp [rest,root,pantsLeafRoot_ne_leaf D leaf hL i i]
  have hStar := connected_leaf_graph_star (pantsLeafRoot D leaf) leaf (pantsLeaf_injective D leaf hL)
    (pantsLeafRoot_ne_leaf D leaf hL) i (fun a =>
      Relation.ReflTransGen.mono (fun b c h => (cut_adjacent_star_iff D leaf hL b c).mp h) _ _
        (hD.2 root (Finset.mem_univ _) a (Finset.mem_univ _)))
  have hAdj (a b : Fin D.components) (ha : a ∈ rest) (hb : b ∈ rest)
      (h : StarRelation (pantsLeafRoot D leaf) leaf a b) : D.AdjacentWithin rest a b :=
    ⟨ha,hb,((cut_adjacent_star_iff D leaf hL a b).mpr h).2.2⟩
  have hConn (a : Fin D.components) (ha : a ∈ rest) :
      Relation.ReflTransGen (D.AdjacentWithin rest) root a ∧
      Relation.ReflTransGen (D.AdjacentWithin rest) a root := by
    rcases hStar.2 a with hr | ⟨e,he⟩
    · subst a
      exact ⟨.refl,.refl⟩
    · exact ⟨Relation.ReflTransGen.single (hAdj root a hroot ha ⟨e,Or.inl ⟨(hStar.1 e).symm,he⟩⟩),
        Relation.ReflTransGen.single (hAdj a root ha hroot ⟨e,Or.inr ⟨he,(hStar.1 e).symm⟩⟩)⟩
  refine ⟨{leaf i}, ⟨⟨leaf i,by simp⟩,⟨root,hroot⟩,(hL i).crossing,?_,?_⟩,?_,rfl⟩
  · refine ⟨⟨leaf i,by simp⟩,?_⟩
    intro a ha b hb
    obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    exact .refl
  · exact ⟨⟨root,hroot⟩,fun a ha b hb => (hConn a ha).2.trans (hConn b hb).1⟩
  · simp [MulticurveCutData.SideGenus,(hL i).genus_zero,(hL i).no_internal]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance sharpSubfamilyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance sharpSubfamilyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- The exact cut from a first collision has a marker in the selected
original subfamily. Restricting the catalogue preserves the same
physical pants and the same joint embedding test for their radius. -/
theorem original_pants_selected_first_collision_sharp_cut
    (RG : MulticurveRestrictionGeometry G H T) (hg : 4 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (p : Fin k → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) (hLen : ∀ i, H.length (κ i) ≤ S)
    {j : ℕ} (sel : Fin j ↪ Fin k)
    (hFail : ¬ Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin j => F)
      (p ∘ sel) (fun _ => R))) :
    ∃ (r : ℕ) (q : T.Orbit g n r) (γ : Fin r → H.Primitive g n X)
      (hγ : T.orbitMem q X γ) (c : Fin (T.cut q).components),
      1 ≤ r ∧ r ≤ 2 ∧ (∑ e, H.length (γ e)) ≤ 4 * S + 8 * R + 1 ∧
      (∀ e, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = c) ∧ (T.cut q).genus c = 0 ∧
      ((((T.cut q).cuspSet {c}).card = 2 ∧ CutGraphData.degree (T.cut q) c = 2) ∨
       (((T.cut q).cuspSet {c}).card = 3 ∧ CutGraphData.degree (T.cut q) c = 1) ∨
       (((T.cut q).cuspSet {c}).card = 4 ∧ CutGraphData.degree (T.cut q) c = 1)) ∧
      ∃ i : Fin j, let region := pruningPieceInterior (Cuts.cut q X γ hγ) c
        pruningPieceInterior (Cuts.cut o X κ hκ) (leaf (sel i)) ⊆ region ∧
        (B).curves.trace (A.primitiveEquiv g n X (κ (sel i))) ⊆ region := by
  classical
  let sub := RG.restrictOrbit sel o
  let κsub := κ ∘ sel
  have hSub : T.orbitMem sub X κsub := RG.orbitMem_restrict sel o X κ hκ
  let Fsub := cutClasses (B).surface hc (B).curves l (physicalCut A X κsub)
  let Qsub := CutComponentRealization.piece (Cuts.cut sub X κsub hSub)
  have hg₁ : 1 ≤ g := by omega
  have hSubLeaf (i : Fin j) : ∃ v : Fin (T.cut sub).components, PantsLeafData (T.cut sub) i v := by
    let U := (T.cut o).cuspSet {leaf (sel i)}
    have hh : H.planarSide (κ (sel i)) = some U :=
      (T.planarSide_iff o X κ hκ hg₁ _ _).mpr
        (pants_leaf_planar_side_of_star (T.cut o) (T.cut_connected o) leaf hLeaf (sel i))
    have hSide := (T.planarSide_iff sub X κsub hSub hg₁ i U).mp hh
    exact planar_two_cusp_leaf (T.cut sub) (T.cut_stable sub) i U hSide
      (hLeaf (sel i)).two_cusps
  choose C hC using hSubLeaf
  obtain ⟨base,hbase,hBaseImage,_⟩ :=
    exists_original_native_area_family A T AC Cuts sub X κsub hSub l
  let psub := base ∘ C
  have hOldCore (i : Fin j) :
      pruningPieceInterior (Cuts.cut o X κ hκ) (leaf (sel i)) =
      pruningPieceInterior (Cuts.cut sub X κsub hSub) (C i) :=
    (moving_edge_marked_leaf_physical_core_eq_of_local_leaf A T AC Cuts sub o X κsub hSub κ hκ
      hg₁ sel (fun _ => rfl) C hC i (leaf (sel i)) (hLeaf (sel i))).1
  have hNewImage (i : Fin j) : sourceImage B hc l Fsub (psub i) =
      (Qsub (C i)).point '' intrinsicInterior (Qsub (C i)).model := hBaseImage (C i)
  let E := sourceIsometry (B).surface hc l
  have hAmbient (i : Fin j) :
      ambientComponentImage l.group F (p (sel i)) = ambientComponentImage l.group Fsub (psub i) := by
    have h := (hY (sel i)).trans ((hOldCore i).trans (hNewImage i).symm)
    change E '' ambientComponentImage l.group F (p (sel i)) =
      E '' ambientComponentImage l.group Fsub (psub i) at h
    have he := congrArg (fun Z => E ⁻¹' Z) h
    simpa only [preimage_image_eq _ E.injective] using he
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l
    (physicalCut A X κ) (physicalCut_simple A T AC o X κ hκ)
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l
    (physicalCut A X κ) (physicalCut_disjoint A T AC o X κ hκ)
  let hsSub := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l
    (physicalCut A X κsub) (physicalCut_simple A T AC sub X κsub hSub)
  let hdSub := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l
    (physicalCut A X κsub) (physicalCut_disjoint A T AC sub X κsub hSub)
  have hNeighborhood (i : Fin j) :
      ambientMap l.group F (p (sel i)) '' coreNeighborhood l.group F (p (sel i)) R =
      ambientMap l.group Fsub (psub i) '' coreNeighborhood l.group Fsub (psub i) R := by
    rw [ambient_coreNeighborhood_eq_metric_radius l.group F (p (sel i)) (hp (sel i)) R,
      ambient_coreNeighborhood_eq_metric_radius l.group Fsub (psub i) (hbase (C i)) R,
      ←closure_ambientComponentImage l.group F (p (sel i)) (hp (sel i)) hs hd,
      ←closure_ambientComponentImage l.group Fsub (psub i) (hbase (C i)) hsSub hdSub,hAmbient i]
  have hFailSub : ¬ Function.Injective
      (jointNeighborhoodProjection l.group (fun _ : Fin j => Fsub) psub (fun _ => R)) := by
    intro hEmb
    apply hFail
    obtain ⟨hPoint,hDis⟩ := (joint_projection_injective_iff l.group _ _ _).mp hEmb
    apply (joint_projection_injective_iff l.group _ _ _).mpr
    refine ⟨fun i => coreNeighborhood_injective_of_sameImage l.group Fsub F (psub i) (p (sel i))
      (hbase (C i)) (hp (sel i)) (hAmbient i).symm R (hPoint i),?_⟩
    intro i i' hNe
    change Disjoint
      (ambientMap l.group F (p (sel i)) '' coreNeighborhood l.group F (p (sel i)) R)
      (ambientMap l.group F (p (sel i')) '' coreNeighborhood l.group F (p (sel i')) R)
    rw [hNeighborhood i,hNeighborhood i']
    exact hDis hNe
  obtain ⟨r,q,γ,hγ,c,hr,hr₂,hB,hStar,hGen,hType,hMarked⟩ :=
    original_pants_first_collision_sharp_cut A T AC Cuts sub X κsub hSub l RG (by omega)
      C hC psub (fun i => hbase (C i)) hNewImage S R hS hR (fun i => hLen (sel i)) hFailSub
  obtain ⟨i,hInc,hWaist⟩ := hMarked hg
  exact ⟨r,q,γ,hγ,c,hr,hr₂,hB,hStar,hGen,hType,i,(hOldCore i).subset.trans hInc,hWaist⟩

end WP.V5.Stage1.FixedEnergy
