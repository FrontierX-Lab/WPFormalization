import Papers.WP.Proof.Combinatorics.ProfilePower.Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.ProfilePower
open Set WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.BoundaryGraph

/-- The TRUE original genus/cusp profile kernel obeys the source scale with
one B,M fixed before g,n and every physical edge length in the full box.
No kernel bound, sup-finiteness or own result is an input. -/
theorem actual_profile_kernel_fixed_profile
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))
    (hCaps : capDegreesOf S U e=capDegrees u0 v0) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ B M : ℝ, 0<B ∧ 0<M ∧ ∀ (g n : ℕ),
      graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      let xs := primitiveSaddleX g n
      xs∈Ioo (0 : ℝ) xCritical ∧
      0≤profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n ∧
      profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n≤
        B*(n : ℝ)*xs^((((∑ i∈U, d i) : ℕ) : ℤ)-1)*
          patternScale (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
            (S.emptyCuspData.internalEdges U).card u0 v0 w U.card g xs := by
  obtain ⟨K,M,hK,hM,ht⟩ := actual_profile_coefficient P G S hS U e hCaps hc hCover h L0 hL0
  let R : ℝ := rootBoxConstant P G S U h d L0+1
  let Q : ℝ := (2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ))
  have hR : 0<R := by dsimp only [R];linarith [rootBoxConstant_nonneg P G S U h d L0]
  have hQ : 0<Q := by dsimp only [Q];positivity
  refine ⟨Q*R*K,M,mul_pos (mul_pos hQ hR) hK,hM,?_⟩
  intro g n hg hN hsize x hx
  have htcoef := ht g n (∑ i∈U, d i) hg hN hsize x hx
  have hbox := actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 x hx
  have hroot : rootVolumeProduct P G S U h d x≤R := hbox.2.trans (by dsimp only [R];linarith)
  have hgT : 2*genusDeficit r q U h+(u0+v0+w)+16≤g := by
    have hb : 2*fixedGraphGenusDeficit (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card (u0+v0+w) U.card+(u0+v0+w)+16≤g :=
      (le_max_left _ _).trans hg
    simpa only [source_genusDeficit S U e h hCover] using hb
  have hdg : genusDeficit r q U h≤g := by omega
  have hnR : 0<((n-1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hnN : 0<n-1 := by exact_mod_cast hnR
  have hn : 1≤n := by omega
  have hParent : Stable g n := by unfold Stable;omega
  let ratio : ℝ := PowerSeries.coeff (n-(∑ i∈U, d i))
    (classifiedGraphSeries P G (u0+v0) w (g-genusDeficit r q U h) (capDegreesOf S U e) (stableDegreesOf S U e)
      (capLengthsOf S U e x) (stableLengthsOf S U e x))/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)
  have hratio : 0≤ratio := by
    apply div_nonneg
    · rw [←actual_classified_series S U e P G]
      exact WP.V5.Stage1.CarrierBox.actual_allocated_coefficient_nonneg P G _ _ _ _
    · rw [parent_coefficient_geometric P G g n hn hParent]
      exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hfactor : (n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ))=(n : ℝ)*Q := by
    dsimp only [Q]
    ring
  have he := actual_classified_profile_parent_ratio S U e P G hS h d g n hn hParent hRoot hN x (fun f => (hx f).1)
  rw [ite_eq_left hdg,hfactor] at he
  refine ⟨htcoef.1,?_⟩
  rw [he]
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQ.le) hbox.1) hratio,?_⟩
  calc
    _ ≤ ((n : ℝ)*Q)*R*ratio :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (mul_nonneg (Nat.cast_nonneg _) hQ.le)) hratio
    _ ≤ ((n : ℝ)*Q)*R*(K*(primitiveSaddleX g n)^((((∑ i∈U, d i) : ℕ) : ℤ)-1)*
        patternScale (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
          (S.emptyCuspData.internalEdges U).card u0 v0 w U.card g (primitiveSaddleX g n)) :=
      mul_le_mul_of_nonneg_left htcoef.2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQ.le) hR.le)
    _ = _ := by ring

end WP.V5.Stage1.ProfilePower
