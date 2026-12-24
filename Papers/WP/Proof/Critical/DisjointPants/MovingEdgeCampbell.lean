import Papers.WP.Proof.Critical.DisjointPants.Integration

/-! The exact Campbell identity (K.9) on arbitrary finite physical windows. -/
noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Critical.DisjointPants
open WP WP.External WP.RandomGeometry MeasureTheory Set
open scoped ENNReal BigOperators

/-- Actual ordered disjoint counts with the original normalized WP volume
and marked complementary surface at the very same physical waist lengths. -/
theorem moving_edge_campbell_K9
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    {g n r : ℕ} (hg : 3 ≤ g) (hn : 2*r ≤ n)
    (S : ℝ) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hIS : ∀ i, I i ⊆ Icc 0 S) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), (windowCount T X S I : ℝ≥0∞) ∂wpProbability G g n) =
      ENNReal.ofReal (((n.descFactorial (2*r) : ℝ)/((2:ℝ)^r*cuspVolume G g n)) *
        ∫ s : Fin r → ℝ in {s | ∀ i, s i ∈ I i},
          wpVolume G g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) s)*∏ i, s i) := by
  have hstab : Stable g (n-r) := by unfold Stable; omega
  have hnr : r ≤ n-r := by omega
  have hEq : pantsWindowVolumeIntegral P g (n-r) r hnr I =
      ∫ s : Fin r → ℝ in {s | ∀ i, s i ∈ I i},
        wpVolume G g (n-r) (activeBoundaryLengths hnr s)*∏ i, s i := by
    unfold pantsWindowVolumeIntegral
    apply setIntegral_congr_fun (pants_window_set_measurable I hI)
    intro s hs
    have h0 : ∀ i, 0 ≤ s i := fun i => (hIS i (hs i)).1
    change boundaryVolumeModel P g (n-r) (activeBoundaryLengths hnr s)*∏ i, s i =
      wpVolume G g (n-r) (activeBoundaryLengths hnr s)*∏ i, s i
    rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g (n-r) _ hstab (activeBoundaryLengths_nonneg hnr s h0)]
  rw [windowCount_probability_lintegral T MI hg hn S I hI hIS,hEq,
    Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]

end WP.V5.Critical.DisjointPants
