import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistRecording
import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.Failure

/-! Native rooted-cut recording of a pants neighborhood collision. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Representation WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.WordClusters WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.TupleAnnular
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.LeafGenerators WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.OriginalIntersections WP.V5.PreassignedCut WP.V5.Stage1.TrueCutRecording
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC in
private theorem boundaries_pos_of_small_area {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (Q : IntrinsicPiece (A.model g n X))
    (QD : IntrinsicRegionData (A.model g n X) Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty)
    (hsmall : Q.model.negativeEuler < (A.model g n X).negativeEuler) :
    0 < Q.model.boundaries := by
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let U := Q.point '' intrinsicInterior Q.model
  have hproper : U ≠ univ := by
    intro he
    have h : B.surface.area U = Q.model.surface.area univ := QD.area_image
    rw [he] at h
    exact hsmall.ne' (negativeEuler_eq_of_area_eq B Q.model h)
  by_contra h
  have hEq : Q.model.boundaries = 0 := by omega
  have hFront : frontier U = ∅ := by
    change frontier (Q.point '' intrinsicInterior Q.model) = _
    rw [QD.frontier_image]
    ext x
    simp [hEq]
  have hSurj : Function.Surjective B.surface.project := by
    intro x
    obtain ⟨y,_,he⟩ := B.surface.surjective_on_domain x
    exact ⟨y,he⟩
  let _ : PreconnectedSpace B.surface.Point :=
    preconnectedSpace_iff_univ.mpr (by
      rw [←hSurj.range_eq]
      exact isPreconnected_range (B.surface.continuous_project hc))
  exact hproper ((isClopen_iff_frontier_eq_empty.mpr hFront).eq_univ hne)

/-- Failure of the radius-(R) joint neighborhood for a subfamily of the
original two-cusp leaves gives a canonical marked cut containing the open
physical pants of one original endpoint. The uniform budget is obtained
from the existing four-generator carrier geometry. -/
theorem original_pants_collision_native_root
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3)
    (pants₀ : ReferencePants R₀ P₀ 0)
    (d S R : ℝ) (hd : 0 < d) (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g n k : ℕ) (o : T.Orbit g n k)
      (X : G.Moduli g n (fun _ => 0)) (κ : Fin k → H.Primitive g n X)
      (hκ : T.orbitMem o X κ)
      (_hB : DeckRegularity (A.model g n X).surface)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀ (β : Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
      (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (_hwaist : ∀ i, H.length (κ i) ∈ Icc d S) (p : Fin k → ℍ) (_hp : ∀ i, p i ∈ cutOpen l.group F)
      (_hY : ∀ i, sourceImage B hc l F (p i) = ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
      (j : ℕ) (sel : Fin j → Fin k), Function.Injective sel →
      Nat.ceil (2 * L / Real.pi) + 3 ≤ g →
      ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin j => F) (p ∘ sel) (fun _ => R)) →
      ∃ (i : Fin j) (a : IntersectingPantsRootRecord B hc β L),
        ((Cuts.cut o X κ hκ).piece (leaf (sel i))).point ''
          intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf (sel i))).model ⊆
        (piece B hc (chosenSourceLift B.surface) β a.window a.vertex).point ''
          intrinsicInterior (piece B hc (chosenSourceLift B.surface) β a.window a.vertex).model := by
  obtain ⟨K,hK,hCollision⟩ :=
    uniform_original_subfamily_neighborhood_failure_bad_carrier A T AC Cuts R₀ P₀ pants₀ d S hd
  let L : ℝ := 2 * (K + 4 * R) * (8 + 8 ^ 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l β leaf hleaf hwaist p hp hY j sel hsel hg hfail
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  obtain ⟨a,SP,roots,s,_hshort,_harea,hArea,hLength,hLower,_,_,_,i,hLeaf,_hWaist⟩ :=
    hCollision g n k o X κ hκ hB l leaf hleaf hwaist p hp hY j sel hsel R hR hfail
  let Q := clusterSupport B hc hB (shortBasedWords a) roots SP s.val s.property
  have hQArea : Q.piece.model.surface.area univ ≤ ENNReal.ofReal (2 * L) := hArea
  have hLen : boundaryLength Q.piece.boundary ≤ 2 * L := hLength
  have hEuler : (Q.piece.model.negativeEuler : ℝ) ≤ 2 * L / Real.pi := by
    rw [Q.piece.model.gauss_bonnet] at hQArea
    have hArea' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * L)).mp hQArea
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q.piece.model.negativeEuler) Real.pi_pos.le]
  let U := Q.piece.point '' intrinsicInterior Q.piece.model
  have hLeafSub : ((Cuts.cut o X κ hκ).piece (leaf (sel i))).point ''
      intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf (sel i))).model ⊆ U :=
    (hY (sel i)) ▸ hLeaf
  have hUne : U.Nonempty := ((cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) (leaf (sel i))).image
    ((Cuts.cut o X κ hκ).piece (leaf (sel i))).point).mono hLeafSub
  have hsmall : Q.piece.model.negativeEuler < B.negativeEuler := by
    exact_mod_cast hEuler.trans_lt (euler_lt_of_large_genus A X _ hg)
  have hpos := boundaries_pos_of_small_area A T AC X Q.piece Q.region hUne hsmall
  obtain ⟨r,hr,σ,o',hσ,hlen,c,hstar,hImage,hE⟩ :=
    exists_actual_intrinsic_piece_star_cut A T AC Cuts X Q.piece Q.region Q.boundary hUne hpos
  obtain ⟨root,hRoot⟩ := actual_star_cut_native_root A T AC Cuts X β (L:=L) hr σ o' hσ
    (hlen.trans (hLen.trans (by linarith))) c hstar (hE ▸ hLower) (hE ▸ hEuler)
  refine ⟨i,root,?_⟩
  exact (hImage.trans hRoot) ▸ hLeafSub

end WP.V5.Stage1.FixedEnergy
