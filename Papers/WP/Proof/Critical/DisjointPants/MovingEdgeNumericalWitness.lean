import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeBoundedRootMarker
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCloseCompetitorComplexity
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCrossingCompetitorComplexity

/-! Numeric augmented-cut witnesses for the original K.11/K.12 marked event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

universe u v w uT
open Set Topology
open scoped UpperHalfPlane MatrixGroups BigOperators Classical

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.TrueCutExpectation

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k)
  (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance exactNumericWitnessDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance exactNumericWitnessFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)

/-- A fine component carrying the approached old waist and every actual
new cuff, inside the marked genus-`g` complement. -/
structure ActualRelativePantsRoot {n k m : ℕ} (D : MulticurveCutData n (k+m))
    (E : MulticurveCutData n k) (ι : Fin k ↪ Fin (k+m)) (leaf : Fin k → Fin E.components) where
  gluing : D.Gluing ι E
  vertex : Fin D.components
  marked : Fin k
  halfSide : Fin 2
  old_side : D.edgeVertex (ι marked,halfSide) = vertex
  parent : gluing.vertexMap vertex = pantsLeafRoot E leaf marked
  new_incidence : ∀ e ∉ range ι, ∃ b : Fin 2, D.edgeVertex (e,b) = vertex
  euler : WP.complexity (D.genus vertex) (D.boundaryCount vertex) ≤ 1

/-- Read the numeric marker from the same actual refined vertex and its
original genus-`g` root. -/
theorem moving_edge_actual_root_numeric_marker
    (hg : 2 ≤ g) (leaf : Fin k → Fin (T.cut o).components)
    (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    {m : ℕ} (q : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
    (R : (T.cut q).Gluing ι (T.cut o)) (v : Fin (T.cut q).components)
    (i : Fin k) (b : Fin 2) (hSide : (T.cut q).edgeVertex (ι i,b) = v)
    (hRoot : R.vertexMap v = pantsLeafRoot (T.cut o) leaf i)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v)
    (hComplexity : WP.complexity ((T.cut q).genus v) ((T.cut q).boundaryCount v) ≤ 1) :
    Nonempty (NumericBadRoot (T.cut q) 1) := by
  have hGenus : (T.cut o).genus (R.vertexMap v) = g := by
    rw [hRoot]
    exact pantsCut_genus_root (T.cut o) leaf hleaf g (T.cut_connected o) i (T.cut_euler o)
  exact (moving_edge_bounded_actual_root_conditional_marker (T.cut q) (T.cut o) R v
    (hGenus.symm ▸ hg) (T.cut_stable q v) hComplexity i b hSide hNew).1

/-- Both kinds of true first-failure arcs have a marked physical cut in the
same original WP orbit and spectral window. No bound on the number of
possible arcs is required. -/
theorem moving_edge_native_or_crossing_relative_witness
    (RG : MulticurveRestrictionGeometry G H T) (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hLength : ∀ i, H.length (κ i) ≤ S)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _ => R)) ∨
      ∃ (i : Fin k) (β : H.Primitive g n X), β ≠ κ i ∧ H.simple β ∧ H.length β ≤ S ∧
        ((B).curves.trace (A.primitiveEquiv g n X β) ∩
          (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty) :
    ∃ (ν : Fin 3) (q : T.Orbit g n (k+ν.val)) (ι : Fin k ↪ Fin (k+ν.val))
      (τ : Fin (k+ν.val) → H.Primitive g n X),
        T.orbitMem q X τ ∧ (∀ i, τ (ι i) = κ i) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) ≤ 4*(S+R) ∧
        Nonempty (ActualRelativePantsRoot (T.cut q) (T.cut o) ι leaf) := by
  have hBase (i j : Fin k) :
      (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j)) ≤ 2*S := by
    split_ifs <;> linarith [hLength i,hLength j]
  have hg₁ : 1 ≤ g := by omega
  rcases hFail with hBad | ⟨i,β,hNe,hSimple,hβLength,hCross⟩
  · obtain ⟨i,j,ℓ,m,_,hShort,hm,q,ι,τ,U,v,b₀,b₁,hτ,hRead,hLen,h₀,h₁,hNe,hRoot,hNew,hCap⟩ :=
      moving_edge_joint_failure_actual_root_witness_with_complexity A T AC Cuts o X κ hκ l
        RG hg₁ leaf hleaf z hz hY R hBad
    have hm' : m < 3 := by split_ifs at hm <;> omega
    refine ⟨⟨m,hm'⟩,q,ι,τ,hτ,hRead,?_,?_⟩
    · linarith [hBase i j]
    · exact ⟨⟨U,v,i,b₀,h₀,hRoot,hNew,hCap⟩⟩
  · obtain ⟨j,ℓ,_,hShort,m,q,ι,τ,hτ,U,v,b₀,b₁,hm,hRead,hLen,h₀,h₁,hNe,hRoot,hNew,hCap⟩ :=
      moving_edge_crossing_competitor_actual_root_witness_with_complexity A T AC Cuts o X κ hκ l
        RG hg₁ leaf hleaf z hz hY i β hNe hSimple hCross
    have hm' : m < 3 := by split_ifs at hm <;> omega
    refine ⟨⟨m,hm'⟩,q,ι,τ,hτ,hRead,?_,?_⟩
    · linarith [hBase i j]
    · exact ⟨⟨U,v,i,b₀,h₀,hRoot,hNew,hCap⟩⟩

theorem moving_edge_native_or_crossing_numeric_witness
    (RG : MulticurveRestrictionGeometry G H T) (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hLength : ∀ i, H.length (κ i) ≤ S)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _ => R)) ∨
      ∃ (i : Fin k) (β : H.Primitive g n X), β ≠ κ i ∧ H.simple β ∧ H.length β ≤ S ∧
        ((B).curves.trace (A.primitiveEquiv g n X β) ∩
          (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty) :
    ∃ (ν : Fin 3) (q : T.Orbit g n (k+ν.val)) (ι : Fin k ↪ Fin (k+ν.val))
      (τ : Fin (k+ν.val) → H.Primitive g n X),
        T.orbitMem q X τ ∧ (∀ i, τ (ι i) = κ i) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) ≤ 4*(S+R) ∧
        Nonempty (NumericBadRoot (T.cut q) 1) := by
  obtain ⟨ν,q,ι,τ,hτ,hRead,hLen,⟨U⟩⟩ := moving_edge_native_or_crossing_relative_witness A T AC Cuts
    o X κ hκ l RG hg leaf hleaf z hz hY R S hR hS hLength hFail
  exact ⟨ν,q,ι,τ,hτ,hRead,hLen,moving_edge_actual_root_numeric_marker T o hg leaf hleaf q ι U.gluing
    U.vertex U.marked U.halfSide U.old_side U.parent U.new_incidence U.euler⟩

/-- Composing with the old-slot embedding counts the added competitor
waist exactly once in the sum over new physical slots. -/
theorem moving_edge_sum_new_with_competitor {k j : ℕ} (ι : Fin (k+1) ↪ Fin j)
    (f : Fin j → ℝ) :
    let J : Fin k ↪ Fin j :=
      (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
    (∑ e ∈ Finset.univ.filter (· ∉ range J),f e) =
      f (ι (Fin.last k)) + ∑ e ∈ Finset.univ.filter (· ∉ range ι),f e := by
  let J : Fin k ↪ Fin j :=
    (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
  have hLast : ι (Fin.last k) ∉ range J := by
    rintro ⟨e,he⟩
    exact Fin.castSucc_ne_last e (ι.injective he)
  have hS : Finset.univ.filter (· ∉ range J) =
      insert (ι (Fin.last k)) (Finset.univ.filter (· ∉ range ι)) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro he
      by_cases he' : e ∈ range ι
      · obtain ⟨b,rfl⟩ := he'
        revert he
        refine Fin.lastCases (fun _ => Or.inl rfl) (fun a ha => ?_) b
        exact False.elim (ha ⟨a,rfl⟩)
      · exact Or.inr he'
    · rintro (rfl | he)
      · exact hLast
      · rintro ⟨b,rfl⟩
        exact he ⟨b.castSucc,rfl⟩
  change (∑ e ∈ Finset.univ.filter (· ∉ range J),f e) = _
  rw [hS,Finset.sum_insert]
  simp

include l in
/-- The true disjoint competitor also gives a single original marked
cut. If the short arc reaches that competitor, its added waist is
counted once in the original length budget. -/
theorem moving_edge_close_disjoint_numeric_witness
    (RG : MulticurveRestrictionGeometry G H T) (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components)
    (hleaf : ∀ j,PantsLeafData (T.cut o) j (leaf j))
    (β : H.Primitive g n X) (U : Finset (Fin n)) (hβ : H.planarSide β = some U)
    (hU : U.card = 2) (hne : ∀ j, β ≠ κ j)
    (hDis : ∀ j, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ j)))
      ((B).curves.trace (A.primitiveEquiv g n X β)))
    (oβ : T.Orbit g n 1) (hβMem : T.orbitMem oβ X (fun _ : Fin 1 => β))
    (bLeaf : Fin 1 → Fin (T.cut oβ).components)
    (hbLeaf : ∀ j,PantsLeafData (T.cut oβ) j (bLeaf j))
    (i : Fin k) (R S : ℝ) (hS : 0 ≤ S) (hLength : ∀ j,H.length (κ j) ≤ S)
    (hβLength : H.length β ≤ S)
    (hNear : ∃ x ∈ range ((Cuts.cut o X κ hκ).piece (leaf i)).point,
      ∃ y ∈ range ((Cuts.cut oβ X (fun _ : Fin 1 => β) hβMem).piece (bLeaf 0)).point, dist x y < R) :
    ∃ (ν : Fin 3) (q : T.Orbit g n (k+ν.val)) (ι : Fin k ↪ Fin (k+ν.val))
      (τ : Fin (k+ν.val) → H.Primitive g n X),
        T.orbitMem q X τ ∧ (∀ j, τ (ι j) = κ j) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) ≤ 4*(S+R) ∧
        Nonempty (NumericBadRoot (T.cut q) 1) := by
  have hBase (j : Fin k) :
      (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j)) ≤ 2*S := by
    split_ifs <;> linarith [hLength i,hLength j]
  have hg₁ : 1 ≤ g := by omega
  obtain ⟨d,ℓ,hPos,hShort,hCase⟩ :=
    moving_edge_close_disjoint_competitor_actual_root_witness_with_complexity A T AC Cuts RG o X κ hκ l
      hg₁ leaf hleaf β U hβ hU hne hDis oβ hβMem bLeaf hbLeaf i R hNear
  rcases hCase with ⟨j,_,m,q,ι,τ,hτ,Q,v,b₀,b₁,hm,hRead,hLen,hSide,_,_,hRoot,hNew,hCap⟩ |
    ⟨_,p,_,_,pLeaf,hPLeaf,_,m,q,ι,τ,hτ,Q,v,b₀,b₁,hm,hRead,hLen,hSide,_,hRoot,hNew,hCap⟩
  · have hm' : m < 3 := by split_ifs at hm <;> omega
    refine ⟨⟨m,hm'⟩,q,ι,τ,hτ,hRead,?_,?_⟩
    · linarith [hBase j]
    · exact moving_edge_actual_root_numeric_marker T o hg leaf hleaf q ι Q v i b₀ hSide hRoot hNew hCap
  · let J : Fin k ↪ Fin (k+1+m) :=
      (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
    have hOld : ∀ j, τ (J j) = κ j := by
      intro j
      change τ (ι j.castSucc) = κ j
      simpa only [Fin.snoc_castSucc] using hRead (Fin.castSucc j)
    have hLast : τ (ι (Fin.last k)) = β := by
      simpa only [Fin.snoc_last] using hRead (Fin.last k)
    have hTotal : (∑ e ∈ Finset.univ.filter (· ∉ range J), H.length (τ e)) ≤ 4*(S+R) := by
      rw [moving_edge_sum_new_with_competitor ι (fun e => H.length (τ e)),hLast]
      linarith [hLength i]
    have hNumeric := moving_edge_actual_root_numeric_marker T p hg pLeaf hPLeaf q ι Q v
      i.castSucc b₀ hSide hRoot hNew hCap
    have h : ∃ (q : T.Orbit g n (k+1+m)) (ι : Fin k ↪ Fin (k+1+m))
        (τ : Fin (k+1+m) → H.Primitive g n X),
        T.orbitMem q X τ ∧ (∀ j, τ (ι j) = κ j) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) ≤ 4*(S+R) ∧
        Nonempty (NumericBadRoot (T.cut q) 1) :=
      ⟨q,J,τ,hτ,hOld,hTotal,hNumeric⟩
    refine ⟨⟨1+m,by omega⟩,?_⟩
    rcases m with _ | m
    · exact h
    · have hm₀ : m = 0 := by omega
      subst m
      exact h

end WP.V5.Critical.DisjointPants
