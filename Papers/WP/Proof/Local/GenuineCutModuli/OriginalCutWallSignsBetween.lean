import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutPhysicalShoreBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallSides

/-! The relative strict sides of the actual walls in the two surfaces
carry one common affine sign choice for each transported wall. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (hf : ∀ i, (b i).deck = f (a i).deck)
  (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
  (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)

include hF hAct in
/-- Every original cut wall has a comparison sign that applies to the
relative positions of all other actual original walls in the two metrics. -/
theorem exists_original_transported_wall_sides :
    ∃ σ : LiftedWall Γ a → Bool, ∀ L M : LiftedWall Γ a, L ≠ M →
      (positiveOtherWall Λ b (originalTransportedWallEquiv Γ Λ a b ha hb f hf L)
          (originalTransportedWallEquiv Γ Λ a b ha hb f hf M) ↔
        if σ L then ¬ positiveOtherWall Γ a L M else positiveOtherWall Γ a L M) := by
  let W := originalTransportedWallEquiv Γ Λ a b ha hb f hf
  have hSide (L : LiftedWall Γ a) : ∃ s : Bool, ∀ M : LiftedWall Γ a, L ≠ M →
      (positiveOtherWall Λ b (W L) (W M) ↔
        if s then ¬ positiveOtherWall Γ a L M else positiveOtherWall Γ a L M) := by
    obtain ⟨i,d,hL⟩ := L.property
    have hNamed : orderedLiftedWall Γ a i d = L := Subtype.ext hL.symm
    subst L
    have hW (i : Fin m) (d : Deck Γ) : W (orderedLiftedWall Γ a i d) = orderedLiftedWall Λ b i (f d) :=
      originalTransportedWallEquiv_ordered Γ Λ a b ha hb f hf i d
    obtain ⟨P,hP,hPP⟩ := exists_original_lifted_wall_frame Γ a i d
    obtain ⟨Q,hQ,hQQ⟩ := exists_original_lifted_wall_frame Λ b i (f d)
    obtain ⟨p,hp,hA⟩ := exists_wallValue_frame_sign Γ a ha (orderedLiftedWall Γ a i d) P hP
    obtain ⟨q,hq,hB⟩ := exists_wallValue_frame_sign Λ b hb (orderedLiftedWall Λ b i (f d)) Q hQ
    have hCompare : p*q = 1 ∨ p*q = -1 := by
      rcases hp with h | h <;> rcases hq with h' | h' <;> norm_num [h,h']
    have hPair (M : LiftedWall Γ a) (hLM : orderedLiftedWall Γ a i d ≠ M)
        (y : ℍ) (hy : y ∈ M.val) (z : ℍ) (hz : z ∈ (W M).val) :
        0 < (P⁻¹ • y).re*(Q⁻¹ • z).re := by
      obtain ⟨j,e,hM⟩ := M.property
      have hNamedM : orderedLiftedWall Γ a j e = M := Subtype.ext hM.symm
      subst M
      rw [hW] at hz
      exact original_transported_wall_physical_shore Γ Λ a b ha hb f hf F hF hAct i j d e hLM
        P Q hP hQ hPP hQQ y hy z hz
    have hNA (M : LiftedWall Γ a) : M.val.Nonempty := by
      obtain ⟨u,_,hu⟩ := native_lifted_wall_isLine Γ a M
      exact ⟨u 0,hu.subset (mem_range_self 0)⟩
    have hNB (M : LiftedWall Λ b) : M.val.Nonempty := by
      obtain ⟨u,_,hu⟩ := native_lifted_wall_isLine Λ b M
      exact ⟨u 0,hu.subset (mem_range_self 0)⟩
    rcases hCompare with hpq | hpq
    · refine ⟨false,fun M hLM => ?_⟩
      simp only [Bool.false_eq_true,ite_false]
      have hAt (y : ℍ) (hy : y ∈ M.val) (z : ℍ) (hz : z ∈ (W M).val) :
          (0 < wallValue Λ b (W (orderedLiftedWall Γ a i d)) z ↔
            0 < wallValue Γ a (orderedLiftedWall Γ a i d) y) := by
        rw [hW,hB,hA]
        have h := hPair M hLM y hy z hz
        have hPos : 0 < (q*(Q⁻¹ • z).re)*(p*(P⁻¹ • y).re) := by
          rw [show (q*(Q⁻¹ • z).re)*(p*(P⁻¹ • y).re) = (p*q)*(P⁻¹ • y).re*(Q⁻¹ • z).re by ring,
            hpq,one_mul]
          exact h
        rcases mul_pos_iff.mp hPos with ⟨ht,hu⟩ | ⟨ht,hu⟩
        · exact iff_of_true ht hu
        · exact iff_of_false ht.not_gt hu.not_gt
      constructor
      · rintro ⟨z,hz,hpos⟩
        obtain ⟨y,hy⟩ := hNA M
        exact ⟨y,hy,(hAt y hy z hz).mp hpos⟩
      · rintro ⟨y,hy,hpos⟩
        obtain ⟨z,hz⟩ := hNB (W M)
        exact ⟨z,hz,(hAt y hy z hz).mpr hpos⟩
    · refine ⟨true,fun M hLM => ?_⟩
      simp only [ite_true]
      have hAt (y : ℍ) (hy : y ∈ M.val) (z : ℍ) (hz : z ∈ (W M).val) :
          (0 < wallValue Λ b (W (orderedLiftedWall Γ a i d)) z ↔
            ¬ 0 < wallValue Γ a (orderedLiftedWall Γ a i d) y) := by
        rw [hW,hB,hA]
        have h := hPair M hLM y hy z hz
        have hNeg : (p*(P⁻¹ • y).re)*(q*(Q⁻¹ • z).re) < 0 := by
          rw [show (p*(P⁻¹ • y).re)*(q*(Q⁻¹ • z).re) = (p*q)*(P⁻¹ • y).re*(Q⁻¹ • z).re by ring,
            hpq,neg_one_mul,neg_mul]
          exact neg_neg_of_pos h
        rcases mul_neg_iff.mp hNeg with ⟨ht,hu⟩ | ⟨ht,hu⟩
        · exact iff_of_false hu.not_gt (not_not.mpr ht)
        · exact iff_of_true hu ht.not_gt
      constructor
      · rintro ⟨z,hz,hpos⟩ ⟨y,hy,hypos⟩
        exact (hAt y hy z hz).mp hpos hypos
      · intro hn
        obtain ⟨y,hy⟩ := hNA M
        obtain ⟨z,hz⟩ := hNB (W M)
        exact ⟨z,hz,(hAt y hy z hz).mpr (fun h => hn ⟨y,hy,h⟩)⟩
  exact ⟨fun L => (hSide L).choose,fun L => (hSide L).choose_spec⟩

end WP.V5.Local.CutTree
