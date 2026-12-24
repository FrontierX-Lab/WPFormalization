import Papers.WP.Proof.Coefficients.ClassifiedWeight.Definitions

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedWeight
open WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.GraphLabels
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

lemma classified_source_euler (h0 k sigma u0 v0 w c g : ℕ) (p : Fin w → ℕ)
    (h : Fin c → ℕ) (hgenus : (∑ i, h i)=h0)
    (hslots : (∑ i, p i)+u0+2*v0+2*sigma=k)
    (hconnected : u0+v0+w+c ≤ k-sigma+1)
    (hg : fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c ≤ g)
    (a : Fin (u0+v0+w) → ℕ)
    (ha : a ∈ joinedAllocations (u0+v0) w
      (g-fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c) p) :
    (∑ i, (a i : ℤ))+(∑ i, (h i : ℤ))+(k : ℤ)-(sigma : ℤ)+1=
      (g : ℤ)+(u0+v0+w : ℕ)+(c : ℤ) := by
  have hpair : sigma ≤ k := by omega
  have hd := connected_genus_deficit_eq h0 k sigma (u0+v0+w) c hpair hconnected
  have hs := joinedAllocations_genus_sum (u0+v0) w _ p a ha
  have hsZ := congrArg (fun n : ℕ => (n : ℤ)) hs
  have hhZ := congrArg (fun n : ℕ => (n : ℤ)) hgenus
  have hdZ := congrArg (fun n : ℕ => (n : ℤ)) hd
  simp only [Nat.cast_sum,Int.ofNat_sub hg] at hsZ
  push_cast at hhZ hdZ ⊢
  omega

lemma classified_source_slots (k sigma u0 v0 w : ℕ) (p : Fin w → ℕ)
    (hslots : (∑ i, p i)+u0+2*v0+2*sigma=k) :
    (∑ i, ((joinedDegrees (capDegrees u0 v0) p i) : ℤ))=(k : ℤ)-2*(sigma : ℤ) := by
  have hsum : (∑ i, joinedDegrees (capDegrees u0 v0) p i)+2*sigma=k := by
    rw [Fin.sum_univ_add]
    simpa only [joinedDegrees,Fin.append_left,Fin.append_right,capDegrees_sum] using
      (show (u0+2*v0)+(∑ i, p i)+2*sigma=k by omega)
  have hz : (∑ i, ((joinedDegrees (capDegrees u0 v0) p i) : ℤ))+2*(sigma : ℤ)=(k : ℤ) :=
    by exact_mod_cast hsum
  omega

/-- Exact finite source classification at the actual WP numerator. The
Euler reduction is derived from connectedness; no genus-loss assumption
or arbitrary numerator is introduced. -/
theorem classified_labeled_weight_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h0 k sigma u0 v0 w c : ℕ) (p : Fin w → ℕ) (h ac kc : Fin c → ℕ)
    (hgenus : (∑ i, h i)=h0) (hCarrierSlots : (∑ i, kc i)=k)
    (hslots : (∑ i, p i)+u0+2*v0+2*sigma=k)
    (hconnected : u0+v0+w+c ≤ k-sigma+1)
    (g n : ℕ) (hn : 1 ≤ n) (hParent : Stable g n) (ha0 : (∑ i, ac i) ≤ n)
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hg : fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c ≤ g)
    (Lc : ∀ i, Fin (capDegrees u0 v0 i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
    (R : ∀ i, Fin (kc i) → ℝ) :
    classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R =
      ((n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))) *
        normalizedCarrierVolumeProduct P G h ac kc R *
          (PowerSeries.coeff (n-∑ i, ac i)
            (classifiedGraphSeries P G (u0+v0) w
              (g-fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c) (capDegrees u0 v0) p Lc Ls) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  unfold classifiedLabeledWeight
  rw [actual_labeled_genus_sum_coefficient P G g n k sigma (u0+v0+w) c
    _ _ _ h ac kc R hn hParent ha0 hCarrier
    (classified_source_euler h0 k sigma u0 v0 w c g p h hgenus hslots hconnected hg)
    (classified_source_slots k sigma u0 v0 w p hslots)
    (by exact_mod_cast hCarrierSlots)]
  rw [joined_series_identification]

end WP.V5.Stage1.ClassifiedWeight
