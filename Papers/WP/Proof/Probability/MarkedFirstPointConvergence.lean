import Papers.WP.Proof.Probability.MarkedFirstTightness
import Papers.WP.Proof.Probability.ClosedProjectionConvergence
import Papers.WP.Proof.External.MarkedFirstPoint

noncomputable section
universe u
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped _root_.Topology ENNReal NNReal Classical

/-- The closed-relation proof allows arbitrary selections and tied source
configurations. Only the limiting first atom must be unique. -/
theorem markedFirstPoint_convergence_of_probability
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Ξ : (n : ℕ) → Ω n → PointMeasure MarkedLengthSpace)
    (S : (n : ℕ) → Ω n → MarkedFirstState)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (F : PointMeasure MarkedLengthSpace → MarkedFirstState)
    (hΞ : ∀ n, AEMeasurable (Ξ n) (μ n))
    (hS : ∀ n, AEMeasurable (S n) (μ n)) (hF : AEMeasurable F Q)
    (hunique : ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)),
      IsUniqueFirstMarkedPoint ξ (F ξ))
    (hbad : Tendsto (fun n => (μ n) {ω | ¬IsFirstMarkedPoint (Ξ n ω) (S n ω)}) atTop (𝓝 0))
    (hescape : MarkedNoEscape μ Ξ) (hLaw : LawConverges μ Ξ Q id) :
    LawConverges μ S Q F := by
  let : MetrizableSpace (PointMeasure MarkedLengthSpace) :=
    (pointMeasure_vague_metrizable_secondCountable MarkedLengthSpace).1
  have hnonzero : ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)), ξ.toMeasure ≠ 0 := by
    filter_upwards [hunique] with ξ hξ
    have hfirst := hξ.2.1
    simp only [IsFirstMarkedPoint, hξ.1, ite_false] at hfirst
    intro hz
    exact hfirst.1 (by simp [hz])
  apply lawConverges_of_closed_projections μ Ξ S Q F hΞ hS hF IsFirstMarkedPoint
    (fun j => markedFirstStateCompact (j : ℝ≥0) j)
    (fun j C => finiteFirstProjection (markedFirstLengthCompact (j : ℝ≥0) j) C)
  · intro j C hC
    exact isClosed_finiteFirstProjection (isCompact_markedFirstLengthCompact _ _) hC
  · intro j C ξ p hfirst hp hC
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, hC, hfirst⟩
  · intro j C
    filter_upwards [hunique] with ξ hξ
    intro hproj
    exact finiteFirstProjection_subset_of_unique _ C ξ (F ξ) hξ hproj
  · exact hbad
  · exact markedFirst_asymptotically_compact_tight μ Ξ S Q hΞ hnonzero hbad hescape hLaw
  · exact hLaw

/-- Full implementation of the original first-point convergence interface,
including changing source spaces and all eventual-probability/AE clauses. -/
theorem markedFirstPointConvergence : WP.External.MarkedFirstPointConvergence.{u} := by
  constructor
  intro Ω _ μ Ξ S Q F hμ hΞ hS hF hQ _hprefix hbad hescape hLaw
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ.and (hΞ.and hS))
  let μtail : (j : ℕ) → Measure (Ω (j + N)) := fun j => μ (j + N)
  let Ξtail : (j : ℕ) → Ω (j + N) → PointMeasure MarkedLengthSpace := fun j => Ξ (j + N)
  let Stail : (j : ℕ) → Ω (j + N) → MarkedFirstState := fun j => S (j + N)
  let (j : ℕ) : IsProbabilityMeasure (μtail j) := (hN (j + N) (Nat.le_add_left N j)).1
  have hΞtail (j : ℕ) : AEMeasurable (Ξtail j) (μtail j) :=
    (hN (j + N) (Nat.le_add_left N j)).2.1
  have hStail (j : ℕ) : AEMeasurable (Stail j) (μtail j) :=
    (hN (j + N) (Nat.le_add_left N j)).2.2
  have hbadTail : Tendsto
      (fun j => (μtail j) {ω | ¬IsFirstMarkedPoint (Ξtail j ω) (Stail j ω)}) atTop (𝓝 0) :=
    hbad.comp (tendsto_add_atTop_nat N)
  have hescapeTail : MarkedNoEscape μtail Ξtail := by
    intro T ε hε
    obtain ⟨K, hK⟩ := hescape T ε hε
    exact ⟨K, (tendsto_add_atTop_nat N).eventually hK⟩
  have hLawTail : LawConverges μtail Ξtail Q id :=
    fun f => (hLaw f).comp (tendsto_add_atTop_nat N)
  have htail := markedFirstPoint_convergence_of_probability μtail Ξtail Stail Q F
    hΞtail hStail hF (hQ.mono fun _ h => h.2) hbadTail hescapeTail hLawTail
  exact fun f => (tendsto_add_atTop_iff_nat N).mp (htail f)

end WP.Probability
