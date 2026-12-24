import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.ParentLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Weight

/-! The actual fixed-genus labelled graph weight in Appendix U.2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Filter Set
open scoped Topology BigOperators
universe u v

namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedWeight WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.GraphLabels WP.V5.Stage1.CarrierBox
open WP.V5.Stage1.StableGenusGamma

/-- Exact fixed-genus limit of the source's actual labelled graph weight
when there is a stable exterior vertex. The coefficient sum includes every
permitted exterior genus allocation. The physical carrier volume product
and the same factorial and power of P appearing in its finite-genus
Mirzakhani weight are retained. -/
theorem actual_fixed_genus_labeled_weight_scaled_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ) (h a kC : Fin c → ℕ)
    (hc : c=1 ∨ c=2) (hw : 0 < w) (hp : ∀ i, 1 ≤ p i)
    (hgenus : (∑ i,h i)=h₀) (hCarrierSlots : (∑ i,kC i)=k)
    (hCarrier : ∀ i, Stable (h i) (a i+kC i)) (hSlots : (∑ i,p i)+u₀+2*v₀+2*σ=k)
    (hConnected : u₀+v₀+w+c≤k-σ+1) (hg : fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c≤g)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let N := g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c
    let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
    let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
    let B := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    let q := capDegrees u₀ v₀
    let Q : ℝ := (2*Real.pi^2)^((σ:ℤ)-(k:ℤ))/(∏ i,((a i).factorial:ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ D : I → Fin w → ℝ, (∀ j i, 0 < D j i) ∧
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (R : ∀ i, Fin (kC i) → ℝ),
        (∀ i j, Lc i j ∈ Icc (0:ℝ) L₀) → (∀ i j, Ls i j ∈ Icc (0:ℝ) L₀) →
        (∀ i j, R i j ∈ Icc (0:ℝ) L₀) →
        Tendsto (fun n : ℕ => classifiedLabeledWeight P G h₀ k σ u₀ v₀ w c p h a kC g n Lc Ls R /
          (n:ℝ)^c*(n:ℝ)^B) atTop
          (𝓝 ((((∑ j : I, (∏ i, ((∏ l, boundaryFactor y₀ (Ls i l))*(D j i/xCritical^(p i)))*
            Real.Gamma ((5*(j.val i:ℝ)-5)/2+p i))/Real.Gamma A)*
            (∏ i, singleBoundaryValue P G 0 (q i) (Lc i) xCritical))*xCritical^(∑ i,a i)/C) *
            (Q*normalizedCarrierVolumeProduct P G h a kC R))) := by
  dsimp only
  let d := fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c
  let Q : ℝ := (2*Real.pi^2)^((σ:ℤ)-(k:ℤ))/(∏ i,((a i).factorial:ℝ))
  have hPair : σ ≤ k := by omega
  have hd := connected_genus_deficit_eq h₀ k σ (u₀+v₀+w) c hPair hConnected
  have hEuler : ((g-d:ℕ):ℤ)+h₀+k-σ+1=(g:ℤ)+u₀+v₀+w+c := by
    have hZ := congrArg (fun n:ℕ=>(n:ℤ)) hd
    have hN : ((g-d:ℕ):ℤ)+(d:ℤ)=(g:ℤ) := by exact_mod_cast Nat.sub_add_cancel hg
    push_cast at hZ
    omega
  obtain ⟨C,hC,D,hD,hlim⟩ := actual_fixed_genus_carrier_scaled_limit P G g (g-d) h₀ k σ u₀ v₀ w
    (∑ i,a i) c hc hw p hp hEuler hSlots L₀ hL₀
  refine ⟨C,hC,D,hD,?_⟩
  intro Lc Ls R hLc hLs _hR
  have hu := (hlim Lc Ls hLc hLs).mul_const (Q*normalizedCarrierVolumeProduct P G h a kC R)
  apply hu.congr'
  filter_upwards [eventually_ge_atTop (max (∑ i,a i) 3)] with n hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hParent : Stable g n := by unfold Stable; omega
  have ha0 : (∑ i,a i) ≤ n := (le_max_left _ _).trans hn
  change _ = classifiedLabeledWeight P G h₀ k σ u₀ v₀ w c p h a kC g n Lc Ls R /
    (n:ℝ)^c * (n:ℝ)^((5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2)
  rw [classified_labeled_weight_coefficient P G h₀ k σ u₀ v₀ w c p h a kC
    hgenus hCarrierSlots hSlots hConnected g n hn1 hParent ha0 hCarrier hg Lc Ls R]
  dsimp only [Q,d]
  ring

end WP.V5.FixedGenusClassified
