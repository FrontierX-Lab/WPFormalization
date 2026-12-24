import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseRecover

/-! At one requested label, charge either a second deep subtree or
the original depth witnessed by the removed subtree itself. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem clip_bound (F : Finset Forest) (x s k a b : ℤ)
    (hF : ∀ t ∈ F, floorLabel (replaceLimb t x s k .nil) x ≤ a ∧
        floorLabel (limb t x s k) k ≤ b) :
    (∑ t ∈ F, treeWeight t) ≤ hitMass (x - a) * hitMass (k - b) := by
  classical
  let G := F.image (clip x s k)
  let L := G.image Prod.fst
  let R := G.image Prod.snd
  have hs : G ⊆ L ×ˢ R := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hl : (∑ t ∈ L, treeWeight t) ≤ hitMass (x - a) := by
    rw [← amount_hit]
    apply amount_finite
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (hF q hq).1
  have hr : (∑ t ∈ R, treeWeight t) ≤ hitMass (k - b) := by
    rw [← amount_hit]
    apply amount_finite
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (hF q hq).2
  let w := fun p : Forest × Forest => treeWeight p.1 * treeWeight p.2
  calc
    _ = ∑ p ∈ G, w p := by
      rw [Finset.sum_image (clip_inj x s k).injOn]
      exact Finset.sum_congr rfl fun _ _ => limb_weight _ _ _ _
    _ ≤ ∑ p ∈ L ×ˢ R, w p := Finset.sum_le_sum_of_subset_of_nonneg hs
      fun _ _ _ => mul_nonneg (treeWeight_pos _).le (treeWeight_pos _).le
    _ = (∑ t ∈ L, treeWeight t) * (∑ t ∈ R, treeWeight t) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [w, Finset.mul_sum]
    _ ≤ _ := mul_le_mul hl hr (Finset.sum_nonneg fun _ _ => (treeWeight_pos _).le)
      (hit_nonneg _)

def deepSkip (s k b : ℤ) (t : Forest) : Prop :=
  scan t 0 s < k ∧ floorLabel (limb t 0 s k) k ≤ k - b

theorem skip_bound (F : Finset Forest) (s k b D : ℤ)
    (hs : k ≤ s) (hF : ∀ t ∈ F, floorLabel t 0 ≤ -D ∧ deepSkip s k b t) :
    (∑ t ∈ F, treeWeight t) ≤
      hitMass D * hitMass b + hitMass (-k) * hitMass (D + k) := by
  classical
  let P := fun t => floorLabel (replaceLimb t 0 s k .nil) 0 ≤ -D
  rw [← Finset.sum_filter_add_sum_filter_not F P]
  have ha := clip_bound (F.filter P) 0 s k (-D) (k - b) (by
    intro t ht
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
    exact ⟨hp, (hF t ht).2.2⟩)
  have hb := clip_bound (F.filter fun t => ¬ P t) 0 s k k (-D) (by
    intro t ht
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨hd, hk, _⟩ := hF t ht
    obtain ⟨he, hh⟩ := limb_floor hs hk
    unfold P at hp
    exact ⟨hh, by omega⟩)
  rw [sub_neg_eq_add, zero_add, sub_sub_cancel] at ha
  rw [zero_sub, sub_neg_eq_add, add_comm k D] at hb
  exact add_le_add ha hb

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
