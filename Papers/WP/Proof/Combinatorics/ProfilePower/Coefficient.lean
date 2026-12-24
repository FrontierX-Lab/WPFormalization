import Papers.WP.Proof.Combinatorics.ProfilePower.RootBox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.ProfilePower
open Set WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile

/-- Substitution of a literal normal cap-degree vector equality. No coefficient
estimate is a hypothesis; the whole estimate is the already proved theorem. -/
lemma coefficient_profile_cap_degrees (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h0 k sigma u0 v0 w c : ℕ) (qcap : Fin (u0+v0) → ℕ) (p : Fin w → ℕ)
    (hq : qcap=capDegrees u0 v0) (hc : c=1 ∨ c=2) (hp : ∀ i, 1≤p i)
    (hslots : (∑ i, p i)+u0+2*v0+2*sigma=k)
    (hconnected : u0+v0+w+c≤k-sigma+1) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ K M : ℝ, 0<K ∧ 0<M ∧ ∀ (g n a0 : ℕ),
      graphGenusThreshold h0 k sigma u0 v0 w c≤g → a0≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      ∀ (Lc : ∀ i, Fin (qcap i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t∈Icc (0 : ℝ) L0) → (∀ i t, Ls i t∈Icc (0 : ℝ) L0) →
      let xs := primitiveSaddleX g n
      xs∈Ioo (0 : ℝ) xCritical ∧
      PowerSeries.coeff (n-a0) (classifiedGraphSeries P G (u0+v0) w
        (g-WP.V5.Stage1.GraphCoefficient.fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c) qcap p Lc Ls)/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)≤
        K*xs^((a0 : ℤ)-1)*patternScale h0 k sigma u0 v0 w c g xs := by
  subst qcap
  exact classified_coefficient_fixed_profile P G h0 k sigma u0 v0 w c p hc hp hslots hconnected L0 hL0

/-- Source coefficient estimate for the TRUE outside physical arrays and
TRUE complete original genus profile. Degree positivity, slots, connectedness
and exact natural deficit are derived from the original S/U graph. -/
theorem actual_profile_coefficient
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))
    (hCaps : capDegreesOf S U e=capDegrees u0 v0) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h : Fin q → ℕ) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ K M : ℝ, 0<K ∧ 0<M ∧ ∀ (g n a0 : ℕ),
      graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card≤g → a0≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      let xs := primitiveSaddleX g n
      xs∈Ioo (0 : ℝ) xCritical ∧
      PowerSeries.coeff (n-a0) (classifiedGraphSeries P G (u0+v0) w
        (g-genusDeficit r q U h) (capDegreesOf S U e) (stableDegreesOf S U e)
        (capLengthsOf S U e x) (stableLengthsOf S U e x))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)≤
        K*xs^((a0 : ℤ)-1)*patternScale (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
          (S.emptyCuspData.internalEdges U).card u0 v0 w U.card g xs := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hp : ∀ i, 1 ≤ stableDegreesOf S U e i := by
    intro i
    exact WP.V5.Stage1.RootedTransfer.outsideDegrees_positive S hS U hU _
  obtain ⟨K,M,hK,hM,ht⟩ := coefficient_profile_cap_degrees P G (∑ i∈U, h i)
    (carrierSlots S.emptyCuspData U) (S.emptyCuspData.internalEdges U).card u0 v0 w U.card
    (capDegreesOf S U e) (stableDegreesOf S U e) hCaps hc hp
    (source_slots S U e hCaps hCover) (source_connected S U e hS hCover) L0 hL0
  refine ⟨K,M,hK,hM,?_⟩
  intro g n a0 hg ha0 hsize x hx
  have hb := ht g n a0 hg ha0 hsize (capLengthsOf S U e x) (stableLengthsOf S U e x)
    (fun _ _ => hx _) (fun _ _ => hx _)
  simpa only [source_genusDeficit S U e h hCover] using hb

end WP.V5.Stage1.ProfilePower
