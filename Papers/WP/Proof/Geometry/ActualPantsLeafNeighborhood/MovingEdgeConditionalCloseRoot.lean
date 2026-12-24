import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCloseCompetitorComplexity
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeNumericalWitness
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgePreservedPants

/-! In the close disjoint competitor case the conditional marked complement
is that of the original tuple, with the competing waist among the new
edges. The actual pointed component and its old labels survive readback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Critical.DisjointPants
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

private theorem original_complement_of_new_incidence {n a k : ℕ}
    (D : MulticurveCutData n a) (E : MulticurveCutData n k)
    {ι : Fin k ↪ Fin a} (Q : D.Gluing ι E)
    (hStable : ∀ v, 2 < 2*D.genus v+D.boundaryCount v)
    (leaf : Fin k → Fin E.components) (hLeaf : ∀ i,PantsLeafData E i (leaf i))
    (v : Fin D.components) (i : Fin k) (b : Fin 2) (hOld : D.edgeVertex (ι i,b) = v)
    (e : Fin a) (s : Fin 2) (hNew : e ∉ range ι) (hSide : D.edgeVertex (e,s) = v) :
    Q.vertexMap v = pantsLeafRoot E leaf i := by
  have hNotLeaf : Q.vertexMap v ≠ leaf i := by
    intro h
    obtain ⟨j,hj,hPants,_⟩ := moving_witness_pants_leaf_unchanged Q hStable i (leaf i) (hLeaf i)
    have hv : v = j := (hj v).mp h
    have hEq : e = ι i :=
      (pantsLeaf_edge_iff D (ι i) j hPants e).mp
        (by fin_cases s <;> [exact Or.inl (hSide.trans hv); exact Or.inr (hSide.trans hv)])
    exact hNew ⟨i,hEq.symm⟩
  let s₀ := if Q.flip i then b.rev else b
  have hs : (if Q.flip i then s₀.rev else s₀) = b := by
    cases h : Q.flip i <;> simp [s₀,h]
  have h : E.edgeVertex (i,s₀) = Q.vertexMap v := by rw [Q.edge_eq,hs,hOld]
  have hCases (s : Fin 2) :
      E.edgeVertex (i,s) = leaf i ∨ E.edgeVertex (i,s) = pantsLeafRoot E leaf i := by
    rcases pantsLeaf_endpoints E leaf hLeaf i with h₀ | h₁ <;>
      fin_cases s <;> tauto
  exact h.symm.trans ((hCases s₀).resolve_left (fun he => hNotLeaf (h.symm.trans he)))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X

include RG hκ in
/-- Forget the provisional competitor cut and retain its actual incidence
on the original marked complement. -/
private theorem conditional_original_gluing_of_competitor
    (leaf : Fin k → Fin (T.cut o).components)
    (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    {m : ℕ} (q : T.Orbit g n (k+1+m)) (ι : Fin (k+1) ↪ Fin (k+1+m))
    (τ : Fin (k+1+m) → H.Primitive g n X) (hτ : T.orbitMem q X τ)
    (i : Fin k) (v : Fin (T.cut q).components) (b₀ b₁ : Fin 2)
    (hRead : ∀ j, τ (ι j.castSucc) = κ j)
    (hOld : (T.cut q).edgeVertex (ι i.castSucc,b₀) = v)
    (hCompetitor : (T.cut q).edgeVertex (ι (Fin.last k),b₁) = v)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v) :
    let J : Fin k ↪ Fin (k+1+m) := (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
    ∃ Q : (T.cut q).Gluing J (T.cut o),
      Q.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      ∀ e ∉ range J, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v := by
  let J : Fin k ↪ Fin (k+1+m) :=
    (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
  have hWitness : T.orbitMem (RG.restrictOrbit J q) X κ := by
    have e : (fun j => τ (J j)) = κ := funext hRead
    exact e ▸ RG.orbitMem_restrict J q X τ hτ
  have hRestrict : RG.restrictOrbit J q = o :=
    (T.orbit_partition X κ (T.orbit_injective o X κ hκ)
      (T.orbit_simple o X κ hκ) (T.orbit_disjoint o X κ hκ)).unique hWitness hκ
  obtain ⟨Q⟩ : Nonempty ((T.cut q).Gluing J (T.cut o)) := hRestrict ▸ RG.cut_restrict J q
  have hAdded : ι (Fin.last k) ∉ range J := by
    rintro ⟨j,hj⟩
    exact Fin.castSucc_ne_last j (ι.injective hj)
  have hParent := original_complement_of_new_incidence (T.cut q) (T.cut o) Q
    (T.cut_stable q) leaf hLeaf v i b₀ hOld (ι (Fin.last k)) b₁ hAdded hCompetitor
  have hAll : ∀ e ∉ range J, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v := by
    intro e he
    by_cases hι : e ∈ range ι
    · obtain ⟨j,rfl⟩ := hι
      revert he
      refine Fin.lastCases (fun _ => ⟨b₁,hCompetitor⟩) (fun a ha => ?_) j
      exact (ha ⟨a,rfl⟩).elim
    · exact hNew e hι
  exact ⟨Q,hParent,hAll⟩

include RG hκ in
/-- When a close arc reaches the competitor, its waist is a new edge of
the marked complement of the original tuple. The same actual vertex gives
the degree-two or fixed-old-end planar factor. -/
theorem conditional_original_root_of_competitor
    (hg : 2 ≤ g) (leaf : Fin k → Fin (T.cut o).components)
    (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    {m : ℕ} (q : T.Orbit g n (k+1+m)) (ι : Fin (k+1) ↪ Fin (k+1+m))
    (τ : Fin (k+1+m) → H.Primitive g n X) (hτ : T.orbitMem q X τ)
    (i : Fin k) (v : Fin (T.cut q).components) (b₀ b₁ : Fin 2)
    (hRead : ∀ j, τ (ι j.castSucc) = κ j)
    (hOld : (T.cut q).edgeVertex (ι i.castSucc,b₀) = v)
    (hCompetitor : (T.cut q).edgeVertex (ι (Fin.last k),b₁) = v)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v)
    (hBound : WP.complexity ((T.cut q).genus v) ((T.cut q).boundaryCount v) ≤ 1) :
    let J : Fin k ↪ Fin (k+1+m) := (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
    ∃ Q : (T.cut q).Gluing J (T.cut o),
      Q.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      let c := Q.vertexMap v
      let D := RefinedComponent.descriptor Q c
      ∃ a : Fin D.components, RefinedComponent.fineVertex Q c a = v ∧
        D.genus a = 0 ∧ D.boundaryCount a = 3 ∧
        (CutGraphData.degree D a = 2 ∨
          CutGraphData.degree D a = 1 ∧ ∃ s : {p : Fin k × Fin 2 // (T.cut o).edgeVertex p = c},
            s.val.1 = i ∧ D.cuspVertex ((Fintype.equivFin ((T.cut o).Boundary c)) (Sum.inr s)) = a) := by
  obtain ⟨Q,hParent,hAll⟩ := conditional_original_gluing_of_competitor T RG o X κ hκ
    leaf hLeaf q ι τ hτ i v b₀ b₁ hRead hOld hCompetitor hNew
  have hGenus : (T.cut o).genus (Q.vertexMap v) = g := by
    rw [hParent]
    exact pantsCut_genus_root (T.cut o) leaf hLeaf g (T.cut_connected o) i (T.cut_euler o)
  exact ⟨Q,hParent,(moving_edge_bounded_actual_root_conditional_marker (T.cut q) (T.cut o) Q v
    (hGenus.symm ▸ hg) (T.cut_stable q v) hBound i b₀ hOld hAll).2⟩

include RG l in
/-- Both first-hit cases of the actual close disjoint competitor give the
conditional planar factor on the original complement and preserve every
original ordered waist. If the competitor is reached, its own
physical waist is part of the new-slot budget. -/
theorem moving_edge_close_disjoint_competitor_original_relative_witness
    (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ j,PantsLeafData (T.cut o) j (leaf j))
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
    ∃ (m : ℕ) (q : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X), m ≤ 2 ∧
      T.orbitMem q X τ ∧ (∀ j, τ (ι j) = κ j) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ 4*(S+R) ∧
      ∃ U : ActualRelativePantsRoot (T.cut q) (T.cut o) ι leaf, U.marked = i := by
  obtain ⟨d,ℓ,hPos,hShort,hCase⟩ :=
    moving_edge_close_disjoint_competitor_actual_root_witness_with_complexity A T AC Cuts RG o X κ hκ l
      (by omega) leaf hLeaf β U hβ hU hne hDis oβ hβMem bLeaf hbLeaf i R hNear
  rcases hCase with ⟨j,_,m,q,ι,τ,hτ,Q,v,b₀,b₁,hm,hRead,hLen,hSide,_,_,hRoot,hNew,hCap⟩ |
    ⟨_,p,_,_,pLeaf,_,_,m,q,ι,τ,hτ,Q,v,b₀,b₁,hm,hRead,hLen,hSide,hComp,hRoot,hNew,hCap⟩
  · have hm' : m ≤ 2 := by split_ifs at hm <;> omega
    have hLen' := hLen
    have hBudget : (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ 4*(S+R) := by
      split_ifs at hLen' <;> linarith [hLength i,hLength j]
    exact ⟨m,q,ι,τ,hm',hτ,hRead,hBudget,⟨Q,v,i,b₀,hSide,hRoot,hNew,hCap⟩,rfl⟩
  · let J : Fin k ↪ Fin (k+1+m) :=
      (⟨Fin.castSucc,Fin.castSucc_injective k⟩ : Fin k ↪ Fin (k+1)).trans ι
    have hOld (j : Fin k) : τ (ι j.castSucc) = κ j := by
      simpa only [Fin.snoc_castSucc] using hRead (Fin.castSucc j)
    have hLast : τ (ι (Fin.last k)) = β := by
      simpa only [Fin.snoc_last] using hRead (Fin.last k)
    have hBudget : (∑ e ∈ Finset.univ.filter (· ∉ range J),H.length (τ e)) ≤ 4*(S+R) := by
      rw [moving_edge_sum_new_with_competitor ι (fun e => H.length (τ e)),hLast]
      linarith [hLength i]
    obtain ⟨Q',hParent,hAll⟩ :=
      conditional_original_gluing_of_competitor T RG o X κ hκ leaf hLeaf q ι τ hτ i v b₀ b₁
        hOld hSide hComp hNew
    rcases m with _ | m
    · exact ⟨1,q,J,τ,by omega,hτ,hOld,hBudget,⟨Q',v,i,b₀,hSide,hParent,hAll,hCap⟩,rfl⟩
    · have hm₀ : m = 0 := by omega
      subst m
      exact ⟨2,q,J,τ,by omega,hτ,hOld,hBudget,⟨Q',v,i,b₀,hSide,hParent,hAll,hCap⟩,rfl⟩

include RG l in
/-- Both first-hit cases of the actual close disjoint competitor give the
conditional planar factor on the original complement and preserve every
original ordered waist. If the competitor is reached, its own
physical waist is part of the new-slot budget. -/
theorem moving_edge_close_disjoint_competitor_original_conditional_witness
    (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ j,PantsLeafData (T.cut o) j (leaf j))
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
    ∃ (m : ℕ) (q : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X), m ≤ 2 ∧
      T.orbitMem q X τ ∧ (∀ j, τ (ι j) = κ j) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ 4*(S+R) ∧
      ∃ (Q : (T.cut q).Gluing ι (T.cut o)) (v : Fin (T.cut q).components),
        Q.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
        let c := Q.vertexMap v
        let D := RefinedComponent.descriptor Q c
        ∃ a : Fin D.components, RefinedComponent.fineVertex Q c a = v ∧
          D.genus a = 0 ∧ D.boundaryCount a = 3 ∧
          (CutGraphData.degree D a = 2 ∨
            CutGraphData.degree D a = 1 ∧ ∃ s : {p : Fin k × Fin 2 // (T.cut o).edgeVertex p = c},
              s.val.1 = i ∧ D.cuspVertex ((Fintype.equivFin ((T.cut o).Boundary c)) (Sum.inr s)) = a) := by
  obtain ⟨m,q,ι,τ,hm,hτ,hRead,hBudget,V,hMark⟩ :=
    moving_edge_close_disjoint_competitor_original_relative_witness A T AC Cuts RG o X κ hκ l
      hg leaf hLeaf β U hβ hU hne hDis oβ hβMem bLeaf hbLeaf i R S hS hLength hβLength hNear
  have hParent : V.gluing.vertexMap V.vertex = pantsLeafRoot (T.cut o) leaf i := by
    simpa only [hMark] using V.parent
  have hOld : (T.cut q).edgeVertex (ι i,V.halfSide) = V.vertex := by
    simpa only [hMark] using V.old_side
  have hGenus : (T.cut o).genus (V.gluing.vertexMap V.vertex) = g := by
    rw [hParent]
    exact pantsCut_genus_root (T.cut o) leaf hLeaf g (T.cut_connected o) i (T.cut_euler o)
  exact ⟨m,q,ι,τ,hm,hτ,hRead,hBudget,V.gluing,V.vertex,hParent,
    (moving_edge_bounded_actual_root_conditional_marker (T.cut q) (T.cut o) V.gluing V.vertex
      (hGenus.symm ▸ hg) (T.cut_stable q V.vertex) V.euler i V.halfSide hOld V.new_incidence).2⟩

end WP.V5.Stage1.LeafNeighborhood
