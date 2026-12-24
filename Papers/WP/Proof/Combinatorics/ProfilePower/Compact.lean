import Papers.WP.Proof.Combinatorics.ProfilePower.Profile

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.ProfilePower
open Set WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ClassifiedWeight

/-- The ACTUAL complete original profile kernel has exact source graph power
2c+1-2h0-k+u-w, on the normal compact density saddle range and n=O(g).
Constants precede g,n and the entire original physical edge box. -/
theorem actual_profile_kernel_polynomial_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))
    (hCaps : capDegreesOf S U e=capDegrees u0 v0) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (g n : ℕ),
      graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      0≤profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n ∧
      profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n≤
        C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ)) := by
  obtain ⟨B,M,hB,hM,ht⟩ := actual_profile_kernel_fixed_profile P G S hS U e hCaps hc hCover h d hRoot L0 hL0
  obtain ⟨D,hD,hfactor⟩ := sourceParameterFactor_box_bound (∑ i∈U, h i)
    (carrierSlots S.emptyCuspData U) (S.emptyCuspData.internalEdges U).card u0 v0 U.card (∑ i∈U, d i) a b ha hb
  refine ⟨B*N*D,M,mul_pos (mul_pos hB hN) hD,hM,?_⟩
  intro g n hg ha0 hsize hng hsaddle x hx
  have ht' := ht g n hg ha0 hsize x hx
  have hg1 : 1≤g := by
    have hp : 0<2*(g : ℝ)-1 := hM.trans_le (hsize.trans (min_le_left _ _))
    by_contra hh
    have hz : g=0 := by omega
    simp only [hz,Nat.cast_zero,mul_zero,zero_sub] at hp
    linarith
  have hgR : 0<(g : ℝ) := by exact_mod_cast (show 0<g by omega)
  let ex : ℤ := 2*(U.card : ℤ)-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ)
  have hpow : 0≤(g : ℝ)^ex := (zpow_pos hgR ex).le
  have hfac : sourceParameterFactor (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
      (S.emptyCuspData.internalEdges U).card u0 v0 U.card (∑ i∈U, d i) (primitiveSaddleX g n)≤D :=
    (le_abs_self _).trans (hfactor _ hsaddle)
  have he : (g : ℝ)*(g : ℝ)^ex=
      (g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ)) := by
    calc
      _ = (g : ℝ)^(1 : ℤ)*(g : ℝ)^ex := by rw [zpow_one]
      _ = (g : ℝ)^(1+ex) := by rw [zpow_add₀ hgR.ne']
      _ = _ := by congr 1;dsimp only [ex];ring
  refine ⟨ht'.2.1,?_⟩
  calc
    _ ≤ B*(n : ℝ)*(sourceParameterFactor (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 U.card (∑ i∈U, d i) (primitiveSaddleX g n))*(g : ℝ)^ex := by
      simpa only [patternScale,sourceParameterFactor,ex,mul_assoc] using ht'.2.2
    _ ≤ B*(n : ℝ)*D*(g : ℝ)^ex :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (mul_nonneg hB.le (Nat.cast_nonneg _))) hpow
    _ ≤ B*(N*(g : ℝ))*D*(g : ℝ)^ex :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hng hB.le) hD.le) hpow
    _ = (B*N*D)*((g : ℝ)*(g : ℝ)^ex) := by ring
    _ = _ := by rw [he]

end WP.V5.Stage1.ProfilePower
