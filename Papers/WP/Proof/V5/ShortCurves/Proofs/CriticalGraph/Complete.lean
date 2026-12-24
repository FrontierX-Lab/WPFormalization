import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalGraph.PartitionPhi
import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalGraph.RateExtensions

noncomputable section
universe u v w z
namespace WP.V5.Stage1.CriticalGraph
open WP WP.External WP.V5.Task2.ShortCurves MeasureTheory
open scoped ENNReal

theorem critical_graph_envelope_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u₀ v₀ w₀ : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w₀)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A * Real.sqrt g → ∀ S : WP.Critical.CutSkeleton k Q,
      S.Connected →
      let h : ℝ := 2 * (g : ℝ) - 2 + n
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * h ^ ((u₀ : ℝ) - w₀ + 1) *
          unstableDiskCuspSeries (n / h) ^ u₀ * unstableAnnulusCuspSeries (n / h) ^ v₀) ∧
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * (g : ℝ) ^ (1 - (w₀ : ℝ) - (v₀ : ℝ) / 2)) ∧
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutMarkedPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * (g : ℝ) ^ (1 - (w₀ : ℝ) - ((v₀ : ℝ) + 1) / 2)) := by
  obtain ⟨C₁,hC₁,G₁,hφ⟩ := critical_cut_source_envelope G T MI k Q u₀ v₀ w₀ hk hQ hw A L hA hL
  obtain ⟨C₂,hC₂,G₂,hr⟩ := critical_cut_estimate_all_cusps G T MI k Q u₀ v₀ w₀ hk hQ A L hA hL
  obtain ⟨C₃,hC₃,G₃,hm⟩ := critical_cut_marked_estimate_all_cusps G T MI k Q u₀ v₀ w₀ hk hQ A L hA hL
  refine ⟨C₁+C₂+C₃,by positivity,max 2 (max G₁ (max G₂ G₃)),?_⟩
  intro g hg n hn S hS
  dsimp only
  have heq : (complexity g n : ℝ) = 2*(g : ℝ)-2+n := by
    unfold complexity
    rw [Nat.cast_sub (by omega : 2 ≤ 2*g+n)]
    push_cast
    ring
  have hd : 0 ≤ unstableDiskCuspSeries ((n : ℝ)/complexity g n) := by
    unfold unstableDiskCuspSeries
    exact tsum_nonneg (fun q => by positivity)
  have ha : 0 ≤ unstableAnnulusCuspSeries ((n : ℝ)/complexity g n) := by
    unfold unstableAnnulusCuspSeries
    exact tsum_nonneg (fun q => by positivity)
  have hnonneg : 0 ≤ (complexity g n : ℝ)^((u₀ : ℝ)-w₀+1)*
      unstableDiskCuspSeries (n/complexity g n)^u₀*
      unstableAnnulusCuspSeries (n/complexity g n)^v₀ := by positivity
  have hC₁le : C₁ ≤ C₁+C₂+C₃ := by linarith
  have hC₂le : C₂ ≤ C₁+C₂+C₃ := by linarith
  have hC₃le : C₃ ≤ C₁+C₂+C₃ := by linarith
  refine ⟨?_,?_,?_⟩
  · have hinc : C₁*(complexity g n : ℝ)^((u₀ : ℝ)-w₀+1)*
        unstableDiskCuspSeries (n/complexity g n)^u₀*
        unstableAnnulusCuspSeries (n/complexity g n)^v₀ ≤
      (C₁+C₂+C₃)*(complexity g n : ℝ)^((u₀ : ℝ)-w₀+1)*
        unstableDiskCuspSeries (n/complexity g n)^u₀*
        unstableAnnulusCuspSeries (n/complexity g n)^v₀ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC₁le hnonneg
    have hb := (hφ g (by omega) n hn S hS).trans (ENNReal.ofReal_le_ofReal hinc)
    simpa only [mul_assoc,heq] using hb
  · exact (hr g (by omega) n hn S hS).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC₂le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  · exact (hm g (by omega) n hn S hS).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC₃le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

end WP.V5.Stage1.CriticalGraph
