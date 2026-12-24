import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWallFrameSign
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallSides
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTwoWallSign

/-! The affine signs on all the original lifted walls reflect the actual
physical relative shores under the original marking. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial

private theorem sign_product_of_signs {x y : ℝ} (h : 0 < x*y) : (0 < x ↔ 0 < y) := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact iff_of_true hx hy
  · exact iff_of_false hx.not_gt hy.not_gt

private theorem sign_neg_product_of_signs {x y : ℝ} (h : x*y < 0) : (0 < y ↔ ¬ 0 < x) := by
  rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact iff_of_false hy.not_gt (not_not.mpr hx)
  · exact iff_of_true hy hx.not_gt

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
  (hs : IsSimpleCut Γ cut) (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ) (ε : Fin m → Bool)
  (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)
  (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
  (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)

include hF hAct in
/-- Each actual lifted wall has an affine sign choice determined from its
physical frame that compares all other actual wall shores, with the indicated signed deck
conjugacies on the original ordered marking. -/
theorem exists_original_marked_wall_sides :
    ∃ σ : LiftedWall Γ cut → Bool, ∀ L M : LiftedWall Γ cut, L ≠ M →
      (positiveOtherWall Γ cut (markedLiftedWallEquiv Γ cut hs f δ ε hf L)
          (markedLiftedWallEquiv Γ cut hs f δ ε hf M) ↔
        if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M) := by
  let W := markedLiftedWallEquiv Γ cut hs f δ ε hf
  have hSide (L : LiftedWall Γ cut) : ∃ b : Bool, ∀ M : LiftedWall Γ cut,
      L ≠ M → (positiveOtherWall Γ cut (W L) (W M) ↔
        if b then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M) := by
    obtain ⟨i,d,hL⟩ := L.property
    have hNamed : orderedLiftedWall Γ cut i d = L := Subtype.ext hL.symm
    subst L
    have hW (i : Fin m) (d : Deck Γ) : W (orderedLiftedWall Γ cut i d) = orderedLiftedWall Γ cut i (f d*δ i) :=
      markedLiftedWallEquiv_ordered Γ cut hs f δ ε hf i d
    obtain ⟨P,hP,hPP⟩ := exists_original_lifted_wall_frame Γ cut i d
    obtain ⟨Q,hQ,hQQ⟩ := exists_original_lifted_wall_frame Γ cut i (f d*δ i)
    obtain ⟨a,ha,hA⟩ := exists_wallValue_frame_sign Γ cut hs (orderedLiftedWall Γ cut i d) P hP
    obtain ⟨b,hb,hB⟩ := exists_wallValue_frame_sign Γ cut hs (orderedLiftedWall Γ cut i (f d*δ i)) Q hQ
    let s : ℝ := if ε i then -1 else 1
    have hs' : s = 1 ∨ s = -1 := by cases hi : ε i <;> simp [s,hi]
    have hCompare : a*b = s ∨ a*b = -s := by
      rcases ha with h | h <;> rcases hb with h' | h' <;> rcases hs' with h'' | h'' <;> norm_num [h,h',h'']
    have hPair (M : LiftedWall Γ cut) (hLM : orderedLiftedWall Γ cut i d ≠ M)
        (y : ℍ) (hy : y ∈ M.val) (z : ℍ) (hz : z ∈ (W M).val) :
        0 < s*(P⁻¹ • y).re*(Q⁻¹ • z).re := by
      obtain ⟨j,e,hM⟩ := M.property
      have hNamedM : orderedLiftedWall Γ cut j e = M := Subtype.ext hM.symm
      subst M
      rw [hW] at hz
      exact original_marked_two_lifted_walls_sign Γ cut hs f δ ε hf F hF hAct i j d e hLM
        P Q hP hQ hPP hQQ y hy z hz
    have hNM (M : LiftedWall Γ cut) : M.val.Nonempty := by
      obtain ⟨v,_,hv⟩ := native_lifted_wall_isLine Γ cut M
      exact ⟨v 0,hv.subset (mem_range_self 0)⟩
    rcases hCompare with hab | hab
    · refine ⟨false,fun M hLM => ?_⟩
      simp only [Bool.false_eq_true,ite_false]
      have hAt (y : ℍ) (hy : y ∈ M.val) (z : ℍ) (hz : z ∈ (W M).val) :
          (0 < wallValue Γ cut (W (orderedLiftedWall Γ cut i d)) z ↔
            0 < wallValue Γ cut (orderedLiftedWall Γ cut i d) y) := by
        rw [hW,hB,hA]
        have h := hPair M hLM y hy z hz
        exact sign_product_of_signs (by
          rw [show (b*(Q⁻¹ • z).re)*(a*(P⁻¹ • y).re) = (a*b)*(P⁻¹ • y).re*(Q⁻¹ • z).re by ring,hab]
          exact h)
      constructor
      · rintro ⟨z,hz,hpos⟩
        obtain ⟨y,hy⟩ := hNM M
        exact ⟨y,hy,(hAt y hy z hz).mp hpos⟩
      · rintro ⟨y,hy,hpos⟩
        obtain ⟨z,hz⟩ := hNM (W M)
        exact ⟨z,hz,(hAt y hy z hz).mpr hpos⟩
    · refine ⟨true,fun M hLM => ?_⟩
      simp only [ite_true]
      have hAt (y : ℍ) (hy : y ∈ M.val) (z : ℍ) (hz : z ∈ (W M).val) :
          (0 < wallValue Γ cut (W (orderedLiftedWall Γ cut i d)) z ↔
            ¬ 0 < wallValue Γ cut (orderedLiftedWall Γ cut i d) y) := by
        rw [hW,hB,hA]
        have h := hPair M hLM y hy z hz
        apply sign_neg_product_of_signs
        rw [show (a*(P⁻¹ • y).re)*(b*(Q⁻¹ • z).re) = (a*b)*(P⁻¹ • y).re*(Q⁻¹ • z).re by ring,hab]
        linarith only [h]
      constructor
      · rintro ⟨z,hz,hpos⟩ ⟨y,hy,hypos⟩
        exact (hAt y hy z hz).mp hpos hypos
      · intro hn
        obtain ⟨y,hy⟩ := hNM M
        obtain ⟨z,hz⟩ := hNM (W M)
        exact ⟨z,hz,(hAt y hy z hz).mpr (fun h => hn ⟨y,hy,h⟩)⟩
  exact ⟨fun L => (hSide L).choose,fun L => (hSide L).choose_spec⟩

end WP.V5.Local.CutTree
