import Papers.WP.Proof.Local.RootedOrbitLinear.Uniform
import Papers.WP.Proof.Local.OneCarrierGraph.Saddle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w z
namespace WP.V5.Stage1.RootedOrbitLinear
open Set WP.External WP.Critical WP.RandomGeometry WP.V5.Stage1.CarrierCount
open scoped Classical ENNReal BigOperators
variable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)

/-- All auxiliary saddle, cusp and size cutoffs are internally discharged.
The regime is the FIXED positive compact interval ell<=n/g<=U. -/
theorem actual_eligible_orbit_positive_compact_linear (r M : ℕ)
    (L0 ell U : ℝ) (hL0 : 0≤L0) (hell : 0<ell) (hLU : ell≤U) :
    ∃ (C : ℝ) (N0 : ℕ), 0<C ∧ 2≤N0 ∧ ∀g n : ℕ,
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      ∀x : Fin r→ℝ, (∀e,x e∈Icc (0 : ℝ) L0) →
        (∑'o : T.Orbit g n r,((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G g n)) ≤
            ENNReal.ofReal (C*(g : ℝ)) := by
  obtain ⟨a,b,Ns,hNs,ha,_hab,hb,hs⟩ :=
    OneCarrierGraph.uniform_positive_density_parent_compact ell U hell hLU
  obtain ⟨C,K,hC,hK,g0,hbound⟩ := actual_eligible_orbit_linear P G H T r M
    L0 a b U hL0 ha hb (hell.trans_le hLU)
  obtain ⟨N1,hN1⟩ := exists_nat_ge (max (K+2) ((K+(M : ℝ)+5)/ell))
  let N0 := max Ns (max g0 N1)
  refine ⟨C,N0,hC,hNs.trans (le_max_left _ _),?_⟩
  intro g n hg hd x hx
  have hgNs : Ns≤g := (le_max_left _ _).trans hg
  have hgg : g0≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgN1 : N1≤g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hg2 : 2≤g := hNs.trans hgNs
  have hgp : (0 : ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hlo : ell*(g : ℝ)≤n := (le_div_iff₀ hgp).mp hd.1
  have hng : (n : ℝ)≤U*(g : ℝ) := (div_le_iff₀ hgp).mp hd.2
  have hgK : K+2≤(g : ℝ) := (le_max_left _ _).trans (hN1.trans (by exact_mod_cast hgN1))
  have hscale : (K+(M : ℝ)+5)/ell≤(g : ℝ) :=
    (le_max_right _ _).trans (hN1.trans (by exact_mod_cast hgN1))
  have hnlarge : K+(M : ℝ)+5≤(n : ℝ) :=
    ((div_le_iff₀ hell).mp hscale).trans (by simpa only [mul_comm] using hlo)
  have hnM : M+2≤n := by
    have hm : (M : ℝ)+2≤(n : ℝ) := by linarith
    exact_mod_cast hm
  obtain ⟨hn2,hsaddle⟩ := hs g n hgNs hd
  have hnsub : ((n-1 : ℕ) : ℝ)=(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤n)];norm_num
  have hsize : K≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) := by
    apply le_min
    · linarith
    · rw [hnsub];linarith
  exact hbound g n hgg hnM hsize hng hsaddle x hx

end WP.V5.Stage1.RootedOrbitLinear
