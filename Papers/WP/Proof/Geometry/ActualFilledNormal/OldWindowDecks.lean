import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallDeckRecognition
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.ParabolicThinCoverage

/-! Actual primitive short decks are preserved by the physical lift of an
old observation, including possible orientation reversal of the lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

private theorem actual_deck_displacement_le_positive_power (G : Subgroup SL(2,ℝ))
    [IsCancelSMul G ℍ] (a : G) (k : ℕ) (hk : 0 < k) (z : ℍ) :
    dist z (a • z) ≤ dist z (a^k • z) := by
  have h := abs_trace_ge_two_of_mem G (a : SL(2,ℝ)) a.property
  change dist z ((a : SL(2,ℝ)) • z) ≤ dist z (((a : SL(2,ℝ)) ^ k) • z)
  rcases lt_or_eq_of_le h with h | h
  · exact hyperbolic_displacement_le_pow _ h k hk z
  · obtain ⟨P,q,hP⟩ := exists_signed_unipotent_frame (a : SL(2,ℝ)) h.symm
    exact parabolic_displacement_le_pow P _ q hP k hk z

/-- With short decks recognized both ways, a genuine primitive deck
transports as a primitive. Every hypothetical root in the target has
smaller displacement and is recognized back inside the same cutoff. -/
theorem old_window_primitive_deck_transport (G H : Subgroup SL(2,ℝ))
    [IsCancelSMul G ℍ] [IsCancelSMul H ℍ] (E : ℍ ≃ᵢ ℍ)
    (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : G, dist (a • o) o < s → ∃ b : H, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : H, dist (b • E o) (E o) < s → ∃ a : G, ∀ z : ℍ, E (a • z) = b • E z)
    (a : G) (ha : dist (a • o) o < s) (haNe : a ≠ 1)
    (haPrim : ∀ b : G, ∀ k : ℕ, 2 ≤ k → b^k ≠ a) :
    ∃ b : H, (∀ z : ℍ, E (a • z) = b • E z) ∧ b ≠ 1 ∧
      (∀ d : H, ∀ k : ℕ, 2 ≤ k → d^k ≠ b) ∧
      translationLength (a : SL(2,ℝ)) = translationLength (b : SL(2,ℝ)) := by
  obtain ⟨b,hb⟩ := hFwd a ha
  have hbNe : b ≠ 1 := by
    intro h
    have hFix := hb o
    rw [h,one_smul] at hFix
    exact haNe (IsCancelSMul.eq_one_of_smul (E.injective hFix))
  have hb' : dist (b • E o) (E o) < s := by
    rwa [← hb o,E.dist_eq]
  have hPrim : ∀ d : H, ∀ k : ℕ, 2 ≤ k → d^k ≠ b := by
    intro d k hk hdk
    have hDist := actual_deck_displacement_le_positive_power H d k (by omega) (E o)
    rw [hdk] at hDist
    have hd' : dist (d • E o) (E o) < s := by
      rw [dist_comm]
      exact hDist.trans_lt (by simpa only [dist_comm] using hb')
    obtain ⟨c,hc⟩ := hBack d hd'
    have hp (j : ℕ) (z : ℍ) : E (c^j • z) = d^j • E z := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,hc,ih]
    have hAct : c^k • o = a • o := E.injective ((hp k o).trans (hdk ▸ (hb o).symm))
    have hFix : (a⁻¹ * c^k) • o = o := by rw [mul_smul,hAct,inv_smul_smul]
    have hEq : c^k = a := by
      calc
        _ = a * (a⁻¹ * c^k) := by group
        _ = a := by rw [IsCancelSMul.eq_one_of_smul hFix,mul_one]
    exact haPrim c k hk hEq
  refine ⟨b,hb,hbNe,hPrim,?_⟩
  have hd (z : ℍ) : dist z (a • z) = dist (E z) (b • E z) := by rw [← hb z,E.dist_eq]
  unfold translationLength
  congr 1
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨E z,(hd z).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := E.surjective z
    exact ⟨w,hd w⟩

/-- Hyperbolicity is intrinsic to the actual conjugated action and survives
orientation reversal. -/
theorem hyperbolic_trace_eq_of_isometric_action (E : ℍ ≃ᵢ ℍ) (A B : SL(2,ℝ))
    (hAB : ∀ z : ℍ, E (A • z) = B • E z) :
    2 < |Matrix.trace A.val| ↔ 2 < |Matrix.trace B.val| := by
  have hFor (F : ℍ ≃ᵢ ℍ) (V W : SL(2,ℝ)) (hVW : ∀ z : ℍ, F (V • z) = W • F z)
      (hV : 2 < |Matrix.trace V.val|) : 2 < |Matrix.trace W.val| := by
    apply hyperbolic_of_positive_axis W (F ∘ hyperbolicAxis V hV)
      (F.isometry.comp (isometry_hyperbolicAxis V hV)) (translationLength V)
      (translationLength_pos V hV)
    intro t
    change W • F (hyperbolicAxis V hV t) = F (hyperbolicAxis V hV (t + translationLength V))
    rw [← hVW,hyperbolicAxis_translates]
  refine ⟨hFor E A B hAB,hFor E.symm B A (fun z => ?_)⟩
  apply E.injective
  rw [E.apply_symm_apply, hAB, E.apply_symm_apply]

end WP.V5.Spectral.ActualFilledNormal
