import Papers.WP.Proof.Local.FullWindowLaws.Restriction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Function
namespace WP.V5.Local.WindowLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup

/-- Injectivity for the literal induced sigma-algebra does not require the
subtype locus to be Borel in the ambient space. -/
theorem induced_subtype_measure_map_injective {α : Type*} [MeasurableSpace α]
    (p : α → Prop) :
    Function.Injective (fun μ : Measure {a : α // p a} => μ.map Subtype.val) := by
  intro μ ν h
  apply Measure.ext
  intro s hs
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have he := congrArg (fun m : Measure α => m t) h
  simpa only [Measure.map_apply measurable_subtype_coe ht] using he

/-- Compatible windows make every finite joint distribution a pushforward
of ONE sufficiently large window distribution. No extension theorem is used. -/
theorem finite_joint_laws_eq {μ ν : Measure ValidWindows}
    (hm : ∀ n : ℕ, μ.map (fun W => W.val n) = ν.map (fun W => W.val n))
    (I : Finset ℕ) :
    (μ.map Subtype.val).map I.restrict = (ν.map Subtype.val).map I.restrict := by
  let n := I.sup id
  have hIn : ∀ i ∈ I, i ≤ n := fun i hi => Finset.le_sup (f := id) hi
  have he : Measurable (fun W : ValidWindows => W.val n) :=
    (measurable_pi_apply n).comp measurable_subtype_coe
  rw [Measure.map_map I.measurable_restrict measurable_subtype_coe,
    Measure.map_map I.measurable_restrict measurable_subtype_coe]
  change μ.map (fun W => I.restrict W.val) = ν.map (fun W => I.restrict W.val)
  rw [joint_window_eq_restriction I n hIn,
    ←Measure.map_map (measurable_finiteWindowRestriction I) he,
    ←Measure.map_map (measurable_finiteWindowRestriction I) he,hm n]

/-- Original full single-window laws determine a finite measure on coherent
windows. This is uniqueness, and makes no existence/Cauchy assertion. -/
theorem coherent_law_eq_of_window_laws_eq {μ ν : Measure ValidWindows}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ n : ℕ, μ.map (fun W => W.val n) = ν.map (fun W => W.val n)) : μ=ν := by
  apply induced_subtype_measure_map_injective FiniteWindowRelations
  let P (I : Finset ℕ) : Measure (I → Configuration PSL2) := (μ.map Subtype.val).map I.restrict
  have hμ : IsProjectiveLimit (μ.map Subtype.val) P := fun _ => rfl
  have hν : IsProjectiveLimit (ν.map Subtype.val) P := fun I => (finite_joint_laws_eq hm I).symm
  exact hμ.unique hν

end WP.V5.Local.WindowLaw
