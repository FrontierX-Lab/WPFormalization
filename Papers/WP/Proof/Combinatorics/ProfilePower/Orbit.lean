import Papers.WP.Proof.Combinatorics.ProfilePower.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.ProfilePower
open Set WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile

/-- The actual ORIGINAL fixed-skeleton orbit classes, filtered only by their
literal fixed root data and complete source exterior profile, obey the exact
graph power. Constants precede g,n,F and the full physical edge box. -/
theorem actual_profile_orbit_polynomial_bound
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
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      0≤(∑ o∈profileOrbits T S F U h d (actualProfileAllocations S U e (g-genusDeficit r q U h)),
        (T.cut o.val).volumeProduct G x)/cuspVolume G g n ∧
      (∑ o∈profileOrbits T S F U h d (actualProfileAllocations S U e (g-genusDeficit r q U h)),
        (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
        C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(u0 : ℤ)-(w : ℤ)) := by
  obtain ⟨C,M,hC,hM,ht⟩ := actual_profile_kernel_polynomial_bound P G S hS U e hCaps hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,?_⟩
  intro g n F hg ha0 hsize hng hsaddle x hx
  have hb' := ht g n hg ha0 hsize hng hsaddle x hx
  refine ⟨?_,?_⟩
  · apply div_nonneg _ ENNReal.toReal_nonneg
    apply Finset.sum_nonneg
    intro o _
    unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · exact (div_le_div_of_nonneg_right
      (actual_classified_original_orbit_sum_le S U e P G H T hS h d g n F x (fun f => (hx f).1))
      (show 0≤cuspVolume G g n from ENNReal.toReal_nonneg)).trans hb'.2

end WP.V5.Stage1.ProfilePower
