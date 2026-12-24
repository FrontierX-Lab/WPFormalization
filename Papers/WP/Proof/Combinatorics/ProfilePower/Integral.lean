import Papers.WP.Proof.Combinatorics.ProfilePower.Orbit
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutIntegralBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v wv z
namespace WP.V5.Stage1.ProfilePower
open Set MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile

/-- Integrate the complete actual source profile kernel against the ORIGINAL
r-edge length/twist Jacobian on bounded windows. The power r=k-sigma is
proved from original incidence, including loops and cross-root seams. -/
theorem actual_profile_kernel_window_integral_bound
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
      ∀ (I : Fin r → Set ℝ), (∀ f, I f⊆Icc (0 : ℝ) L0) →
      (∫⁻ x : Fin r → ℝ in {x | ∀ f, 0≤x f}, pantsWindowTest I x*
        ENNReal.ofReal (profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)*
          ∏ f, ENNReal.ofReal (x f))≤
      ENNReal.ofReal (C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ))*
        (L0^2/2)^(carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)) := by
  obtain ⟨C,M,hC,hM,ht⟩ := actual_profile_kernel_polynomial_bound P G S hS U e hCaps hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,?_⟩
  intro g n hg ha0 hsize hng hsaddle I hI
  have hgR : 0<(g : ℝ) := by
    have hp : 0<2*(g : ℝ)-1 := hM.trans_le (hsize.trans (min_le_left _ _))
    linarith
  have hi := physical_window_lintegral_le_const
    (fun x => profileKernel P G S U h d g n (actualProfileAllocations S U e (g-genusDeficit r q U h)) x/cuspVolume G g n)
    I L0 (C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ)))
    hL0 (mul_nonneg hC.le (zpow_pos hgR _).le) hI (by
      intro x hx
      exact (ht g n hg ha0 hsize hng hsaddle x hx).2)
  conv_rhs => rw [←actual_edge_count S.emptyCuspData U hCover]
  exact hi

/-- The SAME bound holds for the actual ORIGINAL filtered multicurve orbit
volume sum; no orbit count, expectation or decorated per-class MI is data. -/
theorem actual_profile_orbit_window_integral_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,wv} G) (T : MulticurveTopology.{u,v,wv,z} G H)
    {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))
    (hCaps : capDegreesOf S U e=capDegrees u0 v0) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (g n : ℕ)
      (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n))),
      graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (I : Fin r → Set ℝ), (∀ f, I f⊆Icc (0 : ℝ) L0) →
      (∫⁻ x : Fin r → ℝ in {x | ∀ f, 0≤x f}, pantsWindowTest I x*
        ENNReal.ofReal ((∑ o∈profileOrbits T S F U h d (actualProfileAllocations S U e (g-genusDeficit r q U h)),
          (T.cut o.val).volumeProduct G x)/cuspVolume G g n)*∏ f, ENNReal.ofReal (x f))≤
      ENNReal.ofReal (C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ))*
        (L0^2/2)^(carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)) := by
  obtain ⟨C,M,hC,hM,ht⟩ := actual_profile_orbit_polynomial_bound P G H T S hS U e hCaps hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,?_⟩
  intro g n F hg ha0 hsize hng hsaddle I hI
  have hgR : 0<(g : ℝ) := by
    have hp : 0<2*(g : ℝ)-1 := hM.trans_le (hsize.trans (min_le_left _ _))
    linarith
  have hi := physical_window_lintegral_le_const
    (fun x => (∑ o∈profileOrbits T S F U h d (actualProfileAllocations S U e (g-genusDeficit r q U h)),
      (T.cut o.val).volumeProduct G x)/cuspVolume G g n)
    I L0 (C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ)))
    hL0 (mul_nonneg hC.le (zpow_pos hgR _).le) hI (by
      intro x hx
      exact (ht g n F hg ha0 hsize hng hsaddle x hx).2)
  conv_rhs => rw [←actual_edge_count S.emptyCuspData U hCover]
  exact hi

end WP.V5.Stage1.ProfilePower
