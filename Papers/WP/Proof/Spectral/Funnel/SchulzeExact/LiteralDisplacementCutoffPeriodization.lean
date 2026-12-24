import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformLiteralCutoffChart
import Mathlib.Topology.Order.Lattice

/-! The actual moving deck translates of a compactly supported physical
displacement profile are locally a finite maximum, through zero. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Stage1.MarkedPantsFamilyProposal

private def literalDisplacementBranch (g w : FreeGroup Bool) (f : (ℝ≥0 × ℍ) × ℝ → ℝ≥0)
    (p : ℝ≥0 × ℍ) : ℝ≥0 := by
  classical
  exact if IsConj w g then f (p,dist p.2 (wordMatrix (p.1 : ℝ) w • p.2)) else 0

/-- Take the maximum over the true marked conjugacy class. Equal
physical lifts or opposite period orientations never add weight. -/
def literalDisplacementCutoff (g : FreeGroup Bool) (f : (ℝ≥0 × ℍ) × ℝ → ℝ≥0)
    (p : ℝ≥0 × ℍ) : ℝ≥0 :=
  sSup (range fun w => literalDisplacementBranch g w f p)

/-- Only finitely many original marked words can contribute when the
true primitive displacement stays below one fixed physical threshold. -/
theorem continuousOn_literal_displacement_cutoff (g : FreeGroup Bool)
    (f : (ℝ≥0 × ℍ) × ℝ → ℝ≥0) (hf : Continuous f) (D : ℝ) (hD : 0 ≤ D)
    (hf₀ : ∀ p : ℝ≥0 × ℍ, ∀ d : ℝ, D < d → f (p,d) = 0)
    (K : Set ℍ) (hK : IsCompact K) :
    ContinuousOn (literalDisplacementCutoff g f) (univ ×ˢ K) := by
  classical
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  let B := closedBall UpperHalfPlane.I (R+D)
  let W : Set (FreeGroup Bool) := {w | ∃ q ≥ 2, ∃ z ∈ B, sourceHom q w • z ∈ B}
  have hW : W.Finite := normalized_pair_finite_compact_movers_at_endpoint B (isCompact_closedBall _ _)
  let T := hW.toFinset
  let a (w : FreeGroup Bool) := literalDisplacementBranch g w f
  have ha (w : FreeGroup Bool) : Continuous (a w) := by
    by_cases h : IsConj w g
    swap
    · have hBranch : a w = fun _ => (0 : ℝ≥0) := by
        funext p
        simp only [a,literalDisplacementBranch,ite_eq_right h]
      rw [hBranch]
      exact continuous_const
    have hMove : Continuous (fun p : ℝ≥0 × ℍ => wordMatrix (p.1 : ℝ) w • p.2) :=
      ((wordMatrix_continuous w).comp (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
    have hBranch : a w = fun p => f (p,dist p.2 (wordMatrix (p.1 : ℝ) w • p.2)) := by
      funext p
      simp only [a,literalDisplacementBranch,ite_eq_left h]
    rw [hBranch]
    exact hf.comp (continuous_id.prodMk (continuous_snd.dist hMove))
  let U (p : ℝ≥0 × ℍ) := T.sup (fun w => a w p)
  have hU : Continuous U := Continuous.finset_sup_apply (fun w _ => ha w)
  apply hU.continuousOn.congr
  intro p hp
  have hOff (w : FreeGroup Bool) (hw : w ∉ T) : a w p = 0 := by
    by_cases hc : IsConj w g
    swap
    · simp only [a,literalDisplacementBranch,ite_eq_right hc]
    simp only [a,literalDisplacementBranch,ite_eq_left hc]
    apply hf₀
    by_contra hn
    have hdist : dist p.2 (wordMatrix (p.1 : ℝ) w • p.2) ≤ D := le_of_not_gt hn
    have hpB : p.2 ∈ B := closedBall_subset_closedBall (le_add_of_nonneg_right hD) (hR hp.2)
    have hqB : wordMatrix (p.1 : ℝ) w • p.2 ∈ B := by
      have hR' : dist p.2 UpperHalfPlane.I ≤ R := hR hp.2
      have h := (dist_triangle (wordMatrix (p.1 : ℝ) w • p.2) p.2 UpperHalfPlane.I).trans
        (add_le_add (by simpa only [dist_comm] using hdist) hR')
      exact mem_closedBall.mpr (h.trans_eq (add_comm _ _))
    exact hw (hW.mem_toFinset.mpr ⟨sourceParameter p.1,sourceParameter_le p.1,p.2,hpB,hqB⟩)
  have hBnd (w : FreeGroup Bool) : a w p ≤ U p := by
    by_cases hw : w ∈ T
    · change a w p ≤ T.sup (fun j => a j p)
      exact Finset.le_sup (f := fun j => a j p) hw
    · rw [hOff w hw]
      exact bot_le
  have hAB : BddAbove (range fun w => a w p) := ⟨U p,by rintro _ ⟨w,rfl⟩; exact hBnd w⟩
  change sSup (range fun w => a w p) = U p
  apply le_antisymm
  · exact csSup_le (range_nonempty _) (by rintro _ ⟨w,rfl⟩; exact hBnd w)
  · exact Finset.sup_le (fun w _ => le_csSup hAB (mem_range_self w))

/-- The true end profile equals this finite physical maximum whenever
moving to an admissible lift realizes its nonzero value and all lifts
read the same profile or zero. -/
theorem literal_displacement_cutoff_eq (g : FreeGroup Bool)
    (f : (ℝ≥0 × ℍ) × ℝ → ℝ≥0) (p : ℝ≥0 × ℍ) (v : ℝ≥0)
    (hBound : ∀ w, IsConj w g → f (p,dist p.2 (wordMatrix (p.1 : ℝ) w • p.2)) ≤ v)
    (hAttain : v ≠ 0 → ∃ w, IsConj w g ∧ f (p,dist p.2 (wordMatrix (p.1 : ℝ) w • p.2)) = v) :
    literalDisplacementCutoff g f p = v := by
  classical
  have hB (w : FreeGroup Bool) : literalDisplacementBranch g w f p ≤ v := by
    by_cases hw : IsConj w g
    · simpa only [literalDisplacementBranch,ite_eq_left hw] using hBound w hw
    · simp only [literalDisplacementBranch,ite_eq_right hw,zero_le]
  have hAB : BddAbove (range fun w => literalDisplacementBranch g w f p) :=
    ⟨v,by rintro _ ⟨w,rfl⟩; exact hB w⟩
  apply le_antisymm
  · exact csSup_le (range_nonempty _) (by rintro _ ⟨w,rfl⟩; exact hB w)
  by_cases hv : v = 0
  · rw [hv]
    exact bot_le
  · obtain ⟨w,hw,heq⟩ := hAttain hv
    exact le_csSup hAB ⟨w,by simp only [literalDisplacementBranch,ite_eq_left hw,heq]⟩

end WP.V5.Spectral.SchulzeExact
