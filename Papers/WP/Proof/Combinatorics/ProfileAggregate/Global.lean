import Papers.WP.Proof.Combinatorics.ProfileAggregate.StableCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.ProfileAggregate
open Set WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.ClassifiedCoefficient
variable {r q : ℕ}

/-- A computed source genus threshold for one fixed finite original profile. -/
def profileThreshold (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) : ℕ :=
  graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
    (S.emptyCuspData.internalEdges U).card p.one p.two p.stable U.card

/-- Complete actual ORIGINAL fixed-root orbit volume sum, across EVERY
outside genus/cusp profile, has source leading bound O(g^c). The finite
profile constants and threshold are constructed from proved component bounds;
no result field or genus-dependent pool cardinality enters the theorem. -/
theorem actual_full_orbit_leading_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,wv} G) (T : MulticurveTopology.{u,v,wv,z} G H)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∃ g0 : ℕ, ∀ (g n : ℕ)
      (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n))),
      g0≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      0≤(∑ o∈rootFixedOrbits T S F U h d, (T.cut o.val).volumeProduct G x)/cuspVolume G g n ∧
      (∑ o∈rootFixedOrbits T S F U h d, (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
        C*(g : ℝ)^(U.card : ℤ) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have family (p : stableProfiles S U) := WP.V5.Stage1.ProfilePower.actual_profile_orbit_polynomial_bound
    P G H T S hS U p.val.order
    (show ProfileIndex.Valid S U p.val from
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2)
    hc hCover h d hRoot L0 hL0 a b N ha hb hN
  choose Cs Ms hCs hMs bounds using family
  let C : ℝ := 1+∑ p : stableProfiles S U, Cs p
  let M : ℝ := 1+∑ p : stableProfiles S U, Ms p
  let g0 : ℕ := genusDeficit r q U h+1+∑ p : stableProfiles S U, profileThreshold S U h p.val
  have hC : 0<C := by
    have hs : 0≤∑ p : stableProfiles S U, Cs p := Finset.sum_nonneg (fun p _ => (hCs p).le)
    dsimp only [C]
    linarith
  have hM : 0<M := by
    have hs : 0≤∑ p : stableProfiles S U, Ms p := Finset.sum_nonneg (fun p _ => (hMs p).le)
    dsimp only [M]
    linarith
  refine ⟨C,M,hC,hM,g0,?_⟩
  intro g n F hg ha0 hsize hng hsaddle x hx
  have hd : genusDeficit r q U h<g := by dsimp only [g0] at hg;omega
  have hg1 : 1≤g := by omega
  have hgR : (1 : ℝ)≤(g : ℝ) := by exact_mod_cast hg1
  have hscope (p : stableProfiles S U) : profileThreshold S U h p.val≤g := by
    have hp : profileThreshold S U h p.val≤∑ p : stableProfiles S U, profileThreshold S U h p.val :=
      Finset.single_le_sum (f:=fun p : stableProfiles S U => profileThreshold S U h p.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    dsimp only [g0] at hg
    omega
  have hsizep (p : stableProfiles S U) : Ms p ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) := by
    have hp : Ms p≤∑ p : stableProfiles S U, Ms p :=
      Finset.single_le_sum (fun p _ => (hMs p).le) (Finset.mem_univ p)
    have hpM : Ms p≤M := by dsimp only [M];linarith
    exact hpM.trans hsize
  have hpoint (p : stableProfiles S U) :
      (∑ o∈indexedProfileOrbits T S F U h d p.val, (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
        Cs p*(g : ℝ)^(U.card : ℤ) := by
    have hp := bounds p g n F (hscope p) ha0 (hsizep p) hng hsaddle x hx
    have hw : 1≤p.val.stable := (Finset.mem_filter.mp p.property).2
    have he := sourceExponent_le S hS U h p.val hCover hw
    exact hp.2.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hgR he) (hCs p).le)
  refine ⟨?_,?_⟩
  · apply div_nonneg _ ENNReal.toReal_nonneg
    apply Finset.sum_nonneg
    intro o _
    unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · have hsum := div_le_div_of_nonneg_right
      (actual_orbit_sum_le_stable_profiles T S hS F U hU h d hd x)
      (show 0≤cuspVolume G g n from ENNReal.toReal_nonneg)
    conv_rhs at hsum => rw [Finset.sum_div]
    calc
      _ ≤ ∑ p : stableProfiles S U,
          (∑ o∈indexedProfileOrbits T S F U h d p.val, (T.cut o.val).volumeProduct G x)/cuspVolume G g n := hsum
      _ ≤ ∑ p : stableProfiles S U, Cs p*(g : ℝ)^(U.card : ℤ) := Finset.sum_le_sum (fun p _ => hpoint p)
      _ = (∑ p : stableProfiles S U, Cs p)*(g : ℝ)^(U.card : ℤ) := (Finset.sum_mul _ _ _).symm
      _ ≤ C*(g : ℝ)^(U.card : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (le_trans (by norm_num : (0 : ℝ)≤1) hgR) _)
        dsimp only [C]
        linarith

end WP.V5.Stage1.ProfileAggregate
