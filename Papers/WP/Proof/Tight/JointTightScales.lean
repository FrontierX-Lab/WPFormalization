import Papers.WP.Proof.Tight.JointTightActual
import Papers.WP.Proof.Tight.ConnectedOriginal
import Papers.WP.Proof.Tight.JointTightRates

/-! All-density separating estimates with the physical coefficient supplied
by the actual tight generating function. Both scales use the given tight
geodesic topology and its orbit integration on the original probability space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightScales
open Set Filter Finset MeasureTheory External TightMoments TightSeparating TightConnected
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open scoped _root_.Topology BigOperators ENNReal

theorem kernel : TightRates.Kernel jointTightRegions := TightActual.cut_kernel_volume_ratio

universe w z
variable {H : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
  {Q : TightGeodesicGeometry jointGeometry jointTightRegions H}
  (A : TightMulticurveTopology.{0, 0, w, z} jointGeometry jointTightRegions H Q)
  (MI : BuddLionsTightIntegration jointGeometry jointTightRegions H Q A)

include MI in
theorem actual_uniform (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ X, (actualTightSeparatingCount Q A k
          (L / tightScale ((n : ℝ) / (g : ℝ))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε :=
  TightRates.actual_uniform jointTightRegions A kernel MI k L hL

include MI in
theorem source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ X, (actualTightSeparatingCount Q A k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount Q A k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) :=
  TightRates.source_scales jointTightRegions A kernel MI k L hL

/-- The actual normalized series coefficient on the connected cut, with
physical lengths obtained from the current saddle parameter. -/
def connected (k g n : ℕ) (t : Fin (2 * k) → ℝ) (x : ℝ) : ℝ :=
  let Y := inverseY x
  let L := fun i => t i / tightParameterScale Y
  let c := tightVolume jointTightRegions (g - k) (2 * k) n L (fun _ => 0) /
    ((2 * Real.pi ^ 2) ^ (dimension (g - k) (2 * k) + n) * (n.factorial : ℝ))
  c / (realCoeff (Phi jointTheory g) n *
    ((4 * r Y) ^ k * ∏ i, boundaryFactor 0 (t i)))

lemma connected_eq (k g n : ℕ) (hg : k + 3 ≤ g)
    (t : Fin (2 * k) → ℝ) (ht : ∀ i, 0 ≤ t i) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    connected k g n t x =
      realCoeff (momentTightG jointTheory (g - k) (2 * k)
        (fun i => t i / tightParameterScale (inverseY x))) n /
        (realCoeff (Phi jointTheory g) n *
          ((4 * r (inverseY x)) ^ k * ∏ i, boundaryFactor 0 (t i))) := by
  have ha := tightParameterScale_pos _ (inverseY_branch x hx).1
  have hs : Stable (g - k) (2 * k) := by unfold Stable; omega
  unfold connected
  dsimp only
  rw [TightActual.coefficient _ _ hs _ (fun i => div_nonneg (ht i) ha.le)]

theorem connected_saddle (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (ts : ℕ → Fin (2 * k) → ℝ) (ht : ∀ j i, ts j i ∈ Icc (0 : ℝ) B) :
    Tendsto (fun j => connected k (gs j) (ns j) (ts j) (connectedSaddle (gs j) (ns j)))
      atTop (𝓝 1) ∧
    Tendsto (fun j => tightParameterScale (inverseY (connectedSaddle (gs j) (ns j))) /
      tightScale ((ns j : ℝ) / (gs j : ℝ))) atTop (𝓝 1) := by
  refine ⟨?_, tight_connected_original_scale gs ns hg hn⟩
  apply (tight_connected_original_saddle jointTheory k B hB gs ns hg hn ts ht).congr'
  filter_upwards [hg.eventually_ge_atTop (k + 3), hn.eventually_ge_atTop 2] with j hj hnj
  have hx := (connectedSaddle_spec (gs j) (ns j) (by omega) hnj).1
  exact (connected_eq k _ (ns j) hj (ts j) (fun i => (ht j i).1) _ ⟨hx.1.le, hx.2⟩).symm

theorem connected_fixed (k n : ℕ) (c : ℝ) (hc : 0 < c) (B : ℝ) (hB : 0 ≤ B)
    (gs : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (ts : ℕ → Fin (2 * k) → ℝ)
    (ht : ∀ j i, ts j i ∈ Icc (0 : ℝ) B) :
    Tendsto (fun j => connected k (gs j) n (ts j) (c / (2 * (gs j : ℝ) - 2)))
      atTop (𝓝 1) ∧
    Tendsto (fun j => tightParameterScale (inverseY (c / (2 * (gs j : ℝ) - 2))) /
      tightScale ((n : ℝ) / (gs j : ℝ))) atTop (𝓝 1) := by
  have he (g : ℕ) (h : 2 ≤ g) : 2 * (g : ℝ) - 2 = (complexity g 0 : ℝ) := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  constructor
  · apply (tight_connected_original_bounded jointTheory k n c hc B hB gs hg ts ht).congr'
    have hh := connected_complexity_tendsto gs hg
    filter_upwards [hg.eventually_ge_atTop (k + 3),
      connected_small_weight_eventually _ hh c hc.le] with j hj hx
    rw [he _ (show 2 ≤ gs j by omega)]
    exact (connected_eq k _ n hj (ts j) (fun i => (ht j i).1) _ hx).symm
  apply (tight_connected_original_bounded_scale gs hg n c hc).congr'
  filter_upwards [hg.eventually_ge_atTop 2] with j hj
  rw [he _ hj]

theorem connected_density (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, ∀ t : Fin (2 * k) → ℝ,
      (∀ i, t i ∈ Icc (0 : ℝ) B) →
      |tightVolume jointTightRegions (g - k) (2 * k) n
        (fun i => t i / tightScale ((n : ℝ) / (g : ℝ))) (fun _ => 0) /
        ((2 * Real.pi ^ 2) ^ (dimension (g - k) (2 * k) + n) * (n.factorial : ℝ)) /
        (realCoeff (Phi jointTheory g) n *
          ((4 * r (densityY ((n : ℝ) / (g : ℝ)))) ^ k * ∏ i, boundaryFactor 0 (t i))) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨G, hG⟩ := tight_connected jointTheory k B hB ε hε
  refine ⟨max G (k + 3), ?_⟩
  intro g hg n t ht
  have hs : Stable (g - k) (2 * k) := by unfold Stable; omega
  have ha := tightScale_pos ((n : ℝ) / (g : ℝ)) (by positivity)
  rw [TightActual.coefficient _ _ hs _ (fun i => div_nonneg (ht i).1 ha.le)]
  exact hG g (by omega) n t ht

end WP.V5.GenuineChildCut.TightScales
end
