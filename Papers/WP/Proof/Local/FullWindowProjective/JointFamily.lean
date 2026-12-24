import Papers.WP.Proof.Local.FullWindowProjective.RestrictionAlgebra

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport

/-- The actual finite joint law is a pushforward of ONE largest integer
window; no arbitrary joint law or desired compatibility is a field. -/
def directedJointLaw (ν : ℕ → Measure (Configuration PSL2)) (I : Finset ℕ) :
    Measure (I → Configuration PSL2) := (ν (I.sup id)).map (finiteWindowRestriction I)

theorem directedJointLaw_isProbability (ν : ℕ → Measure (Configuration PSL2))
    (hν : ∀ n, IsProbabilityMeasure (ν n)) (I : Finset ℕ) :
    IsProbabilityMeasure (directedJointLaw ν I) := by
  let := hν (I.sup id)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_finiteWindowRestriction I).aemeasurable).mpr inferInstance

theorem directedJointLaw_projective (ν : ℕ → Measure (Configuration PSL2))
    (hν : ∀ n m : ℕ, n ≤ m → (ν m).map (restrictConfiguration (window (n : ℝ)))=ν n) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ => Configuration PSL2) (directedJointLaw ν) := by
  intro I J hJI
  have hJImax : J.sup id ≤ I.sup id := Finset.sup_le fun i hi =>
    Finset.le_sup (f := id) (hJI hi)
  calc
    directedJointLaw ν J =
        ((ν (I.sup id)).map (restrictConfiguration (window ((J.sup id : ℕ) : ℝ)))).map
          (finiteWindowRestriction J) :=
      congrArg (fun μ : Measure (Configuration PSL2) => μ.map (finiteWindowRestriction J))
        (hν (J.sup id) (I.sup id) hJImax).symm
    _=(ν (I.sup id)).map (finiteWindowRestriction J) := by
      rw [Measure.map_map (measurable_finiteWindowRestriction J)
        (measurable_restrictConfiguration _ (measurable_integer_window (J.sup id))),
        finiteRestriction_after_integer J (J.sup id) (fun i hi => Finset.le_sup (f := id) hi)]
    _=(directedJointLaw ν I).map (Finset.restrict₂ (π := fun _ : ℕ => Configuration PSL2) hJI) := by
      have hm : ((ν (I.sup id)).map (finiteWindowRestriction I)).map
          (Finset.restrict₂ (π := fun _ : ℕ => Configuration PSL2) hJI) =
          (ν (I.sup id)).map
            (Finset.restrict₂ (π := fun _ : ℕ => Configuration PSL2) hJI ∘ finiteWindowRestriction I) :=
        Measure.map_map (Finset.measurable_restrict₂ hJI) (measurable_finiteWindowRestriction I)
      rw [coordinateRestriction_finiteRestriction] at hm
      exact hm.symm

theorem directedJointLaw_singleton_coordinate (ν : ℕ → Measure (Configuration PSL2)) (n : ℕ)
    (hn : ∀ᵐ q ∂ν n, RealizableAt n q) :
    (directedJointLaw ν {n}).map (fun t => t ⟨n,Finset.mem_singleton_self n⟩)=ν n := by
  have hfix : restrictConfiguration (window (n : ℝ)) =ᵐ[ν n] id :=
    hn.mono fun _ hq => restriction_fixed_of_realizable hq
  rw [directedJointLaw,Measure.map_map (measurable_pi_apply _) (measurable_finiteWindowRestriction _)]
  simp only [Finset.sup_singleton]
  change (ν n).map (restrictConfiguration (window (n : ℝ)))=ν n
  exact (Measure.map_congr hfix).trans (Measure.map_id)

end WP.V5.Local.WindowProjective
