import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedLaplaceBanks
import Papers.WP.Proof.Analysis.PainleveBorelGevrey

/-! The proved finite-deformation/Watson estimate, instantiated on the same
actual local data and transported to every allowed fixed lateral angle. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter MeasureTheory Complex
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveCCHActual
open scoped Topology

theorem actual_ordered_rescaled_gevrey (φ : ℝ) (hφ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ∃ C B R : ℝ, 0 < C ∧ 0 < B ∧ 0 < R ∧ ∀ L : ℕ, ∀ x : ℝ, R ≤ x →
      ‖(Real.rpow x (1 / 2) : ℂ) * exp (x : ℂ) * orderedLaplaceJump φ x -
        ((-2 * I) * actualCCHLocalS) * (∑ j ∈ Finset.range L,
          (Real.Gamma ((1 / 2 : ℝ) + (j : ℝ)) / x ^ j) •
            WP.coeff (fun z : ℂ => actualCCHLocalAlpha (1 + z)) j)‖ ≤
        C * B ^ L * (L.factorial : ℝ) / x ^ L := by
  obtain ⟨ψ, C, B, R, hψ, hψπ, hC, hB, hR, hgev⟩ :=
    cch_rescaled_jump_gevrey actualCCHData
  obtain ⟨T, _, he⟩ := orderedLaplaceJump_angle_independent φ ψ hφ hφπ hψ hψπ
  refine ⟨C, B, max R T, hC, hB, lt_max_of_lt_left hR, ?_⟩
  intro L x hx
  rw [he x ((le_max_right _ _).trans hx)]
  exact hgev L x ((le_max_left _ _).trans hx)

end WP.Analysis.PainleveOrderedJumpActual
