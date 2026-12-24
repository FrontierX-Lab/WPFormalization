import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Dictionary
import Papers.WP.Proof.External.Classical.SchulzeFunnel.PrimitiveCount

/-! OWN compact-parameter synthesis from the precise LOCAL published count
target. No summability, density, limit or desired analytic result is assumed.
The LOCAL target has one isolated exact Root-approved ordinary leaf;
all compact synthesis below is a true OWN proof. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelCompact
open WP.V5.Spectral.SchulzeExact WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Set
open scoped NNReal UpperHalfPlane

theorem compact_primitive_count_of_local (hlocal : LocalPrimitiveCountTarget)
    (S : ℝ) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ≥0, (s : ℝ) ≤ S → ∀ r : ℝ, 0 < r →
      Set.Finite {a : Classes.Primitive (sourceGroup s) | Classes.length (sourceGroup s) a ≤ r} ∧
        (Nat.card {a : Classes.Primitive (sourceGroup s) // Classes.length (sourceGroup s) a ≤ r} : ℝ)
          ≤ C * Real.exp r := by
  classical
  choose U hU hm C hC hb using hlocal
  let top : ℝ≥0 := ⟨S, hS.le⟩
  have hcover : Icc (0 : ℝ≥0) top ⊆ ⋃ i : ℝ≥0, U i := by
    intro s _
    exact mem_iUnion.mpr ⟨s, hm s⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hU hcover
  refine ⟨1 + ∑ i ∈ t, C i, ?_, ?_⟩
  · have hn : 0 ≤ ∑ i ∈ t, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
    linarith
  · intro s hs r hr
    have hst : s ∈ Icc (0 : ℝ≥0) top := ⟨zero_le, hs⟩
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.mp (ht hst)
    obtain ⟨hf, hbound⟩ := hb i s hsi r hr
    refine ⟨hf, hbound.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos r).le
    have hc := Finset.single_le_sum (fun j (_hj : j ∈ t) => (hC j).le) hi
    linarith

theorem compact_positive_primitive_count_of_local (hlocal : LocalPrimitiveCountTarget)
    (S : ℝ) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Waist, s.val ≤ S → ∀ r : ℝ, 0 < r →
      Set.Finite {a : Classes.Primitive (actualFunnelGroup s) | Classes.length (actualFunnelGroup s) a ≤ r} ∧
        (Nat.card {a : Classes.Primitive (actualFunnelGroup s) // Classes.length (actualFunnelGroup s) a ≤ r} : ℝ)
          ≤ C * Real.exp r := by
  obtain ⟨C, hC, hb⟩ := compact_primitive_count_of_local hlocal S hS
  refine ⟨C, hC, ?_⟩
  intro s hs r hr
  exact hb ⟨s.val, s.property.le⟩ hs r hr

/-- Genuine source-facing compact-family count, with the precise published
LOCAL input supplied internally and no desired count/summability field. -/
theorem compact_primitive_count (S : ℝ) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ≥0, (s : ℝ) ≤ S → ∀ r : ℝ, 0 < r →
      Set.Finite {a : Classes.Primitive (sourceGroup s) | Classes.length (sourceGroup s) a ≤ r} ∧
        (Nat.card {a : Classes.Primitive (sourceGroup s) // Classes.length (sourceGroup s) a ≤ r} : ℝ)
          ≤ C * Real.exp r :=
  compact_primitive_count_of_local SchulzePrior.local_primitive_count S hS

/-- Original positive-waist group, exact source length, all r>0. -/
theorem compact_positive_primitive_count (S : ℝ) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Waist, s.val ≤ S → ∀ r : ℝ, 0 < r →
      Set.Finite {a : Classes.Primitive (actualFunnelGroup s) | Classes.length (actualFunnelGroup s) a ≤ r} ∧
        (Nat.card {a : Classes.Primitive (actualFunnelGroup s) // Classes.length (actualFunnelGroup s) a ≤ r} : ℝ)
          ≤ C * Real.exp r :=
  compact_positive_primitive_count_of_local SchulzePrior.local_primitive_count S hS

end WP.V5.Spectral.FunnelCompact
