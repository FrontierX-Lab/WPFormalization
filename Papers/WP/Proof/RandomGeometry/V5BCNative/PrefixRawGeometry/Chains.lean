import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixRawGeometry.Gluing

/-! ALL finite chains inside the actual common prefix, for arbitrary REAL
terminal trees; every saved finite side tree is included in its entirety. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixRawGeometry
open Common VertexRoot FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

theorem actual_common_prefix_chain_cost (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (n : ℕ) (p : Fin (n+1) → OutsideRaw (.inl t) (spinePath w h)) :
    (∑ i : Fin n,linkCost (.inl t) (rawInclusion _ _ (p i.castSucc)) (rawInclusion _ _ (p i.succ)))=
      ∑ i : Fin n,linkCost (.inr w)
        (rawInclusion _ _ (rawEquiv w t h T ht (p i.castSucc)))
        (rawInclusion _ _ (rawEquiv w t h T ht (p i.succ))) :=
  Finset.sum_congr rfl fun i _ => actual_link w t h T ht (p i.castSucc) (p i.succ)

theorem actual_common_prefix_chain_inverse (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (n : ℕ) (p : Fin (n+1) → OutsideRaw (.inr w) (spinePath w h)) :
    ∃ q : Fin (n+1) → OutsideRaw (.inl t) (spinePath w h),
      (∀ i,rawEquiv w t h T ht (q i)=p i) ∧
      (∀ i,(rawInclusion _ _ (q i)).1.val=(rawInclusion _ _ (p i)).1.val ∧ (q i).2=(p i).2) ∧
      (∑ i : Fin n,linkCost (.inl t) (rawInclusion _ _ (q i.castSucc)) (rawInclusion _ _ (q i.succ)))=
        ∑ i : Fin n,linkCost (.inr w) (rawInclusion _ _ (p i.castSucc)) (rawInclusion _ _ (p i.succ)) := by
  let q : Fin (n+1) → OutsideRaw (.inl t) (spinePath w h) := fun i => (rawEquiv w t h T ht).symm (p i)
  have he (i : Fin (n+1)) : rawEquiv w t h T ht (q i)=p i := (rawEquiv w t h T ht).apply_symm_apply _
  refine ⟨q,he,?_,?_⟩
  · intro i
    exact ⟨rfl,rfl⟩
  · simpa only [he] using actual_common_prefix_chain_cost w t h T ht n q

end WP.V5.Brownian.BC.PrefixRawGeometry
