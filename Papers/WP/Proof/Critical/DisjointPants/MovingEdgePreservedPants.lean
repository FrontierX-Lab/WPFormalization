import Papers.WP.Proof.RandomGeometry.PantsCutClassification
import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! Additional witness cuts cannot subdivide a marked two-cusp pants
leaf. Its original cusp labels and physical waist survive in the same
augmented cut used for the K.11 Campbell calculation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Critical.DisjointPants

open Finset WP.External WP.RandomGeometry
open scoped BigOperators Classical

variable {n r q : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n q}
  {ι : Fin q ↪ Fin r} (R : D.Gluing ι E)

/-- For a stable physical augmented cut of a marked tuple, the chamber
over an original two-cusp pants leaf is a single actual leaf with the
same designated waist and original cusp subset. -/
theorem moving_witness_pants_leaf_unchanged
    (hStable : ∀ a, 2 < 2*D.genus a+D.boundaryCount a)
    (e : Fin q) (c : Fin E.components) (hLeaf : PantsLeafData E e c) :
    ∃ a : Fin D.components,
      (∀ b, R.vertexMap b = c ↔ b=a) ∧ PantsLeafData D (ι e) a ∧
      D.cuspSet {a} = E.cuspSet {c} := by
  let U := univ.filter (fun a => R.vertexMap a=c)
  let J := univ.filter (fun j : Fin r => j∉Set.range ι ∧ R.vertexMap (D.edgeVertex (j,0))=c)
  have hU (a : Fin D.components) : a∈U ↔ R.vertexMap a=c := by simp [U]
  have hCusp : D.cuspSet U = E.cuspSet {c} := by
    ext i
    simp only [MulticurveCutData.cuspSet,mem_filter,mem_univ,true_and,hU,R.cusp_eq,mem_singleton]
  have hInner : D.internalEdges U = J := by
    ext j
    simp only [MulticurveCutData.internalEdges,J,mem_filter,mem_univ,true_and,hU]
    constructor
    · rintro ⟨h₀,h₁⟩
      refine ⟨?_,h₀⟩
      rintro ⟨k,rfl⟩
      have hN : k∉E.internalEdges {c} := by rw [hLeaf.no_internal]; simp
      apply hN
      simp only [MulticurveCutData.internalEdges,mem_filter,mem_univ,true_and,mem_singleton]
      rw [R.edge_eq,R.edge_eq]
      cases hFlip : R.flip k <;> simp [h₀,h₁]
    · rintro ⟨hj,h₀⟩
      exact ⟨h₀,(R.deleted_same_vertex j hj).symm.trans h₀⟩
  have hCross : D.crossingEdges U = {ι e} := by
    have hRetain (k : Fin q) : ι k ∈ D.crossingEdges U ↔ k ∈ E.crossingEdges {c} := by
      simp only [MulticurveCutData.crossingEdges,mem_filter,mem_univ,true_and,hU,mem_singleton]
      rw [R.edge_eq,R.edge_eq]
      cases hFlip : R.flip k <;> simp [Xor,or_comm]
    ext j
    constructor
    · intro hj
      have hRet : j∈Set.range ι := by
        by_contra hn
        have he := R.deleted_same_vertex j hn
        simp only [MulticurveCutData.crossingEdges,mem_filter,mem_univ,true_and,hU] at hj
        rw [he] at hj
        simp at hj
      obtain ⟨k,rfl⟩ := hRet
      have h := (hRetain k).mp hj
      rw [hLeaf.crossing,mem_singleton] at h
      subst k
      simp
    · rw [mem_singleton]
      rintro rfl
      apply (hRetain e).mpr
      rw [hLeaf.crossing]
      simp
  have hEuler := R.genus_euler c
  change E.genus c+U.card=(∑ a ∈ U,D.genus a)+J.card+1 at hEuler
  rw [hLeaf.genus_zero,zero_add,←hInner] at hEuler
  have hInc := cut_boundary_incidence_sum D U
  rw [hCusp,hLeaf.two_cusps,hCross,card_singleton] at hInc
  have hStableSum : 3*U.card ≤ 2*(∑ a ∈ U,D.genus a)+(∑ a ∈ U,D.boundaryCount a) := by
    calc
      _ = ∑ _ ∈ U, (3:ℕ) := by simp [mul_comm]
      _ ≤ ∑ a ∈ U, (2*D.genus a+D.boundaryCount a) := sum_le_sum (fun a _ => hStable a)
      _ = _ := by rw [sum_add_distrib,mul_sum]
  have hCard : U.card=1 := by omega
  obtain ⟨a,ha⟩ := card_eq_one.mp hCard
  have he (b : Fin D.components) : R.vertexMap b=c ↔ b=a := by rw [←hU,ha,mem_singleton]
  refine ⟨a,he,?_,?_⟩
  · rw [ha,sum_singleton,card_singleton] at hEuler
    refine ⟨by omega,?_,Finset.card_eq_zero.mp (by omega),?_⟩
    · rw [←ha,hCusp,hLeaf.two_cusps]
    · rwa [←ha]
  · rwa [←ha]

end WP.V5.Critical.DisjointPants
