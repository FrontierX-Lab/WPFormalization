import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpCoarsening
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExactArcComplexity
import Papers.WP.Proof.RandomGeometry.PantsCutStar
import Papers.WP.Proof.Geometry.ActualCutCoarseningArea
import Papers.WP.Proof.Spectral.Supercritical.OriginalBranchArea.Dictionary

/-! The short original cut produced by a first collision of the pants collars. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

universe u v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.V5.Critical.DisjointPants WP.V5.EndpointCuts WP.V5.Stage1.SourceBranchArea

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance sharpCollisionDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance sharpCollisionFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- A first collision produces the original short marked cut, with its
distinguished planar component of type (0,2,2), (0,3,1), or (0,4,1).
Only the new physical cuffs are kept. The old waist incident to the fine
root is glued back; a new cuff with two sides at the marked component
is still counted once in the total length. -/
theorem original_pants_first_collision_sharp_cut
    (RG : MulticurveRestrictionGeometry G H T) (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (p : Fin k → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) (hLen : ∀ i, H.length (κ i) ≤ S)
    (hFail : ¬ Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) p (fun _ => R))) :
    ∃ (r : ℕ) (q : T.Orbit g n r) (γ : Fin r → H.Primitive g n X)
      (hγ : T.orbitMem q X γ) (c : Fin (T.cut q).components),
      1 ≤ r ∧ r ≤ 2 ∧
      (∑ e, H.length (γ e)) ≤ 4 * S + 8 * R + 1 ∧
      (∀ e, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = c) ∧ (T.cut q).genus c = 0 ∧
      ((((T.cut q).cuspSet {c}).card = 2 ∧ CutGraphData.degree (T.cut q) c = 2) ∨
       (((T.cut q).cuspSet {c}).card = 3 ∧ CutGraphData.degree (T.cut q) c = 1) ∨
       (((T.cut q).cuspSet {c}).card = 4 ∧ CutGraphData.degree (T.cut q) c = 1)) ∧
      (4 ≤ g → ∃ i : Fin k, let region := pruningPieceInterior (Cuts.cut q X γ hγ) c
        pruningPieceInterior (Cuts.cut o X κ hκ) (leaf i) ⊆ region ∧
        (B).curves.trace (A.primitiveEquiv g n X (κ i)) ⊆ region) := by
  classical
  obtain ⟨i,j,ℓ,m,_,hShort,hm,w,old,τ,U,v,b,_,hτ,hRead,hNewLength,hSide,_,_,hRoot,hNew,hCap⟩ :=
    moving_edge_joint_failure_actual_root_witness_with_complexity A T AC Cuts o X κ hκ l RG
      (by omega) leaf hleaf p hp hY R hFail
  let D := T.cut w
  have hRootGen : (T.cut o).genus (U.vertexMap v) = g := by
    rw [hRoot]
    exact pantsCut_genus_root (T.cut o) leaf hleaf g (T.cut_connected o) i (T.cut_euler o)
  obtain ⟨hNativeGen,hNativeEnds,hNativeSides,_⟩ :=
    moving_edge_bounded_actual_root_marker D (T.cut o) U v (hRootGen.symm ▸ hg)
      (T.cut_stable w v) hCap i b hSide hNew
  choose fineLeaf hFineFiber hFineLeaf _ using fun e =>
    moving_witness_pants_leaf_unchanged U (T.cut_stable w) e (leaf e) (hleaf e)
  have hFineNe (e : Fin k) : v ≠ fineLeaf e := by
    intro he
    have h := (hFineFiber e v).mpr he
    have hzero := (hleaf e).genus_zero
    rw [h] at hRootGen
    omega
  let edges := (Finset.univ : Finset (Fin (k + m))).filter (fun e => e ∉ range old)
  let r := edges.card
  let u := edges.equivFin.symm
  let fresh : Fin r ↪ Fin (k + m) := ⟨fun e => (u e).val,
    fun e f h => u.injective (Subtype.ext h)⟩
  have hfresh (e : Fin (k + m)) : e ∈ range fresh ↔ e ∉ range old := by
    constructor
    · rintro ⟨f,rfl⟩
      exact (Finset.mem_filter.mp (u f).property).2
    · intro he
      let a : ↥edges := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
      exact ⟨u.symm a, congrArg Subtype.val (u.apply_symm_apply a)⟩
  have hSlots (e : Fin (k + m)) : e ∈ range old ↔ e ∉ range fresh := by
    rw [hfresh,not_not]
  have hr : r = m := by
    have he := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + m)))) (fun e => e ∈ range old)
    have ho : (Finset.univ.filter (fun e => e ∈ range old)) = Finset.univ.map old := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Set.mem_range]
    rw [ho,Finset.card_map,Finset.card_univ,Fintype.card_fin,Finset.card_univ,Fintype.card_fin] at he
    change k + r = k + m at he
    omega
  let q := RG.restrictOrbit fresh w
  let γ := τ ∘ fresh
  have hγ : T.orbitMem q X γ := RG.orbitMem_restrict fresh w X τ hτ
  obtain ⟨V⟩ := RG.cut_restrict fresh w
  let c := V.vertexMap v
  obtain ⟨hGen,hFiberSize,hType⟩ :=
    coarsened_pants_collision_profile V hSlots fineLeaf hFineLeaf v hFineNe hNativeGen hNativeEnds
      ⟨i,b,hSide⟩ hNativeSides
  have hLength : (∑ f, H.length (γ f)) = ∑ e ∈ edges, H.length (τ e) := by
    calc
      _ = ∑ e : ↥edges, H.length (τ e.val) :=
        Fintype.sum_equiv u _ _ (fun _ => rfl)
      _ = _ := (Finset.sum_subtype (p := fun e => e ∈ edges) edges (fun _ => Iff.rfl)
        (fun e : Fin (k + m) => H.length (τ e))).symm
  have hStar (f : Fin r) : ∃ s : Fin 2, (T.cut q).edgeVertex (f,s) = c := by
    have hf : fresh f ∉ range old := (hfresh _).mp ⟨f,rfl⟩
    obtain ⟨s,hs⟩ := hNew (fresh f) hf
    refine ⟨if V.flip f then s.rev else s,?_⟩
    rw [V.edge_eq]
    cases hFlip : V.flip f <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev] <;>
      exact congrArg V.vertexMap hs
  have hr₀ : 1 ≤ r := by
    have hpos : 0 < CutGraphData.degree (T.cut q) c := by
      change _ ∨ _ ∨ _ at hType
      rcases hType with h | h | h <;>
        have hd : CutGraphData.degree (T.cut q) c = _ := h.2 <;> rw [hd] <;> decide
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp hpos
    exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt e.val.1.isLt)
  have hBudget : (if i=j then H.length (κ i) else H.length (κ i) + H.length (κ j)) ≤ 2*S := by
    split_ifs <;> linarith [hLen i,hLen j]
  have hr₂ : r ≤ 2 := by rw [hr]; split_ifs at hm <;> omega
  refine ⟨r,q,γ,hγ,c,hr₀,hr₂,?_,hStar,hGen,hType,?_⟩
  · rw [hLength]
    change (∑ e ∈ Finset.univ.filter (· ∉ range old), H.length (τ e)) ≤ _
    linarith only [hNewLength,hBudget,hShort,hS,hR]
  intro hg₄
  let Fine := Cuts.cut w X τ hτ
  let Coarse := Cuts.cut q X γ hγ
  let actual := actualRefinementParent AC Cuts fresh hτ hγ v
  let fibre := Finset.univ.filter (fun a : Fin D.components => V.vertexMap a = c)
  obtain ⟨hFibre,_⟩ := coarsening_fiber_of_pants_waists V hSlots fineLeaf hFineLeaf v hFineNe
  let near := Finset.univ.filter (fun j : Fin k => D.edgeVertex (old j,0) = v ∨ D.edgeVertex (old j,1) = v)
  change fibre = insert v (near.image fineLeaf) at hFibre
  have hFineEuler (a : Fin D.components) (ha : a ∈ fibre) : (Fine.piece a).model.negativeEuler = 1 := by
    have ht : D.genus a = 0 ∧ D.boundaryCount a = 3 := by
      rw [hFibre,Finset.mem_insert,Finset.mem_image] at ha
      rcases ha with rfl | ⟨e,_,rfl⟩
      · exact ⟨hNativeGen,hNativeEnds⟩
      · exact ⟨(hFineLeaf e).genus_zero,pantsLeaf_boundaryCount D (old e) (fineLeaf e) (hFineLeaf e)⟩
    have hE := (Fine.piece a).model.euler_eq
    rw [Fine.genus_eq a,Nat.add_assoc,←original_boundaryCount_eq_model A T w X τ hτ Fine a] at hE
    change (Fine.piece a).model.negativeEuler + 2 = 2 * D.genus a + D.boundaryCount a at hE
    rcases ht with ⟨hg₀,hb₀⟩
    omega
  have hActualSmall : (Coarse.piece actual).model.surface.area univ ≤
      ENNReal.ofReal (3 * (2 * Real.pi)) := by
    have hArea := actual_coarsening_area_le_fine_fiber AC Cuts fresh hτ hγ l actual
    have hSame : (Finset.univ.filter (fun a => actualRefinementParent AC Cuts fresh hτ hγ a = actual)) = fibre := by
      ext a
      simp only [actual,fibre,Finset.mem_filter,Finset.mem_univ,true_and,c,
        actual_refinement_parent_eq_iff_gluing AC Cuts fresh hτ hγ V]
    rw [hSame] at hArea
    calc
      _ ≤ ∑ a ∈ fibre, (Fine.piece a).model.surface.area univ := hArea
      _ = ∑ _ ∈ fibre, ENNReal.ofReal (2 * Real.pi) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Fine.piece a).model.gauss_bonnet,hFineEuler a ha]
        simp
      _ = (fibre.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 3 * ENNReal.ofReal (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hFiberSize) (by positivity)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hActual : actual = c := by
    by_cases hVertices : 3 ≤ (T.cut q).components
    · obtain ⟨σ,hσ,hLabels⟩ := actual_refinement_factors_preserving_retained_labels AC Cuts fresh hτ hγ V
      have hId := labelled_incidence_map_eq_of_three_vertices (T.cut q) (T.cut_connected q) hVertices σ hLabels
      rw [show actual = σ c from hσ v,hId]
    · by_contra hNe
      have hCard : (T.cut q).components = 2 := by
        have hTwo : 1 < Fintype.card (Fin (T.cut q).components) :=
          Fintype.one_lt_card_iff.mpr ⟨actual,c,hNe⟩
        rw [Fintype.card_fin] at hTwo
        omega
      have hNe' : c ≠ actual := fun h => hNe h.symm
      have hAll : (Finset.univ : Finset (Fin (T.cut q).components)) = {c,actual} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        simp [hCard,hNe']
      have hEuler := T.cut_euler q
      rw [hAll,Finset.sum_insert (by simpa using hNe'),Finset.sum_singleton,hGen,hCard] at hEuler
      have hHigh : 3 ≤ (T.cut q).genus actual := by omega
      have hPhysEuler := (Coarse.piece actual).model.euler_eq
      rw [Coarse.genus_eq actual] at hPhysEuler
      have hHighE : 4 ≤ (Coarse.piece actual).model.negativeEuler := by omega
      rw [(Coarse.piece actual).model.gauss_bonnet] at hActualSmall
      have hL := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 3 * (2 * Real.pi))).mp hActualSmall
      nlinarith [Real.pi_pos, show (4 : ℝ) ≤ ((Coarse.piece actual).model.negativeEuler : ℝ) by exact_mod_cast hHighE]
  have hMarkNear : i ∈ near := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    fin_cases b
    · exact Or.inl hSide
    · exact Or.inr hSide
  have hLeafFibre : V.vertexMap (fineLeaf i) = c := by
    have hmem : fineLeaf i ∈ fibre := by
      rw [hFibre]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hMarkNear,rfl⟩)
    exact (Finset.mem_filter.mp hmem).2
  have hOldCore := (moving_edge_marked_leaf_physical_core_eq_of_local_leaf A T AC Cuts o w X κ hκ τ hτ
    (by omega) old hRead leaf hleaf i (fineLeaf i) (hFineLeaf i)).1
  have hActualLeaf : actualRefinementParent AC Cuts fresh hτ hγ (fineLeaf i) = actual :=
    (actual_refinement_parent_eq_iff_gluing AC Cuts fresh hτ hγ V (fineLeaf i) v).mpr hLeafFibre
  have hLeafIncl := actualRefinementParent_subset AC Cuts fresh hτ hγ (fineLeaf i)
  rw [hActualLeaf,hActual] at hLeafIncl
  change (Fine.piece (fineLeaf i)).point '' intrinsicInterior (Fine.piece (fineLeaf i)).model ⊆ _ at hLeafIncl
  rw [hOldCore] at hLeafIncl
  refine ⟨i,hLeafIncl,?_⟩
  intro x hx
  have hxFineFront : x ∈ frontier (pruningPieceInterior Fine v) := by
    apply (mem_pruningPiece_frontier (ho := hτ) AC Cuts).mpr
    refine ⟨old i,b,hSide,?_⟩
    change x ∈ (B).curves.trace (A.primitiveEquiv g n X (τ (old i)))
    rwa [hRead]
  have hxCoarse : x ∈ cutComplement A γ := by
    intro e he
    have hf : fresh e ≠ old i := fun h => ((hSlots _).mp ⟨i,rfl⟩) ⟨e,h⟩
    have hDis := (AC.disjoint_iff g n X _ _ ((T.orbit_injective w X τ hτ).ne hf)).mp
      (T.orbit_disjoint w X τ hτ (fresh e) (old i) hf)
    exact Set.disjoint_left.mp hDis he (by rwa [hRead])
  have hRootIncl := actualRefinementParent_subset AC Cuts fresh hτ hγ v
  change pruningPieceInterior Fine v ⊆ pruningPieceInterior Coarse actual at hRootIncl
  rw [hActual] at hRootIncl
  have hh := closure_mono hRootIncl (frontier_subset_closure hxFineFront)
  rw [closure_eq_self_union_frontier] at hh
  refine hh.resolve_right ?_
  intro hfront
  obtain ⟨e,_,_,he⟩ := (mem_pruningPiece_frontier (ho := hγ) AC Cuts).mp hfront
  exact hxCoarse e he

end WP.V5.Stage1.FixedEnergy
