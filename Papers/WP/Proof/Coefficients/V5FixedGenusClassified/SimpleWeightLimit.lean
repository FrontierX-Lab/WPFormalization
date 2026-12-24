import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.ParentLimit
import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointSimple

/-! Fixed-genus endpoint asymptotics for the actual simple-cut graph weight. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Filter Set
open scoped Topology BigOperators
universe u v

namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedWeight WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.StableGenusGamma

/-- The actual unrooted simple-cut genus/cusp allocation weight in fixed
genus, after rescaling by the original endpoint penalty power. This uses
the same actual parent and the exact P^{-q} simple-cut prefactor. -/
theorem actual_fixed_genus_simple_labeled_weight_scaled_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g q u₀ v₀ w : ℕ) (hq : q=1 ∨ q=2) (hw : 0 < w) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hSlots : (∑ i,p i)+u₀+2*v₀=2*q) (hConnected : u₀+v₀+w≤q+1)
    (hg : fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q ≤ g) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let N := g-fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q
    let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
    let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
    let B := (3*(q:ℝ)-3*u₀-v₀)/2
    let s := capDegrees u₀ v₀
    ∃ C : ℝ, 0 < C ∧ ∃ D : I → Fin w → ℝ, (∀ j i, 0 < D j i) ∧
      ∀ (Lc : ∀ i, Fin (s i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i j, Lc i j ∈ Icc (0:ℝ) L₀) → (∀ i j, Ls i j ∈ Icc (0:ℝ) L₀) →
        Tendsto (fun n : ℕ => actualSimpleClassifiedLabeledWeight P G q u₀ v₀ w p g n Lc Ls /
          (n:ℝ)^q*(n:ℝ)^B) atTop
          (𝓝 ((((∑ j : I, (∏ i, ((∏ l, boundaryFactor y₀ (Ls i l))*(D j i/xCritical^(p i)))*
            Real.Gamma ((5*(j.val i:ℝ)-5)/2+p i))/Real.Gamma A)*
            (∏ i, singleBoundaryValue P G 0 (s i) (Lc i) xCritical))/C) * (2*Real.pi^2)^(-(q:ℤ)))) := by
  dsimp only
  let d := fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q
  let Q : ℝ := (2*Real.pi^2)^(-(q:ℤ))
  have hConn : u₀+v₀+w+q ≤ 2*q-0+1 := by omega
  have hd := connected_genus_deficit_eq 0 (2*q) 0 (u₀+v₀+w) q (by omega) hConn
  have hEuler : ((g-d:ℕ):ℤ)+0+(2*q:ℕ)-0+1=(g:ℤ)+u₀+v₀+w+q := by
    have hZ : d + (u₀+v₀+w)+q = 2*q+1 := by simpa only [zero_add,add_zero] using hd
    have hN : ((g-d:ℕ):ℤ)+(d:ℤ)=(g:ℤ) := by exact_mod_cast Nat.sub_add_cancel hg
    omega
  obtain ⟨C,hC,D,hD,hlim⟩ := actual_fixed_genus_carrier_scaled_limit P G g (g-d) 0 (2*q) 0 u₀ v₀ w
    0 q hq hw p hp hEuler (by simpa only [mul_zero,add_zero] using hSlots) L₀ hL₀
  refine ⟨C,hC,D,hD,?_⟩
  intro Lc Ls hLc hLs
  have hB : (5*(0:ℝ)+3*(((2*q:ℕ):ℝ)-u₀-q)-0-v₀)/2=(3*(q:ℝ)-3*u₀-v₀)/2 := by push_cast;ring
  have hu := (hlim Lc Ls hLc hLs).mul_const Q
  simp only [Nat.cast_zero,Nat.sub_zero,pow_zero,mul_one,hB] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn1 : 1 ≤ n := by omega
  have hParent : Stable g n := by unfold Stable; omega
  change _ = actualSimpleClassifiedLabeledWeight P G q u₀ v₀ w p g n Lc Ls /
    (n:ℝ)^q * (n:ℝ)^((3*(q:ℝ)-3*u₀-v₀)/2)
  rw [actual_simple_classified_weight_coefficient P G q u₀ v₀ w g n p hSlots hConnected hg hn1 hParent Lc Ls]
  dsimp only [Q,d]
  ring

end WP.V5.FixedGenusClassified
