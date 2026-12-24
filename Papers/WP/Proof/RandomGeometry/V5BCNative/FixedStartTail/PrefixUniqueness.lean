import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.ClassicalSpine

/-! Finite full-prefix laws determine the actual infinite full trajectory.
Only finite-measure projective uniqueness from Mathlib is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Preorder
namespace WP.V5.Brownian.BC.FixedStartTail
open Common

lemma measurable_prefixToHistory (n : ℕ) :
    Measurable (fun p : PrefixData (n+1) => fun i : Finset.Iic n =>
      p ⟨i.val,by have hi := Finset.mem_Iic.mp i.property; omega⟩) := by
  exact Measurable.of_eval fun _ => measurable_pi_apply _

lemma full_trajectory_eq_of_prefix (μ ν : Measure Trajectory) [IsFiniteMeasure ν]
    (h : ∀ n, μ.map (takePrefix n)=ν.map (takePrefix n)) : μ=ν := by
  have hI (n : ℕ) : μ.map (frestrictLe n)=ν.map (frestrictLe n) := by
    have hh := congrArg (fun m : Measure (PrefixData (n+1)) => m.map
      (fun p => fun i : Finset.Iic n => p ⟨i.val,by have hi := Finset.mem_Iic.mp i.property; omega⟩))
      (h (n+1))
    simp only [Measure.map_map (measurable_prefixToHistory n) (Common.measurable_takePrefix (n+1))] at hh
    exact hh
  let P : (I : Finset ℕ) → Measure (I → SpineStep) := fun I => ν.map I.restrict
  have hν : IsProjectiveLimit ν P := fun _ => rfl
  have hμ : IsProjectiveLimit μ P := by
    intro I
    let n := I.sup id
    have hs : I ⊆ Finset.Iic n := Finset.subset_Iic_sup_id I
    have hm : Measurable (Finset.restrict₂ (π := fun _ : ℕ => SpineStep) hs : (Finset.Iic n → SpineStep) → (I → SpineStep)) :=
      Measurable.of_eval fun i => by
        change Measurable (fun x : Finset.Iic n → SpineStep => x ⟨i.val,hs i.property⟩)
        exact measurable_pi_apply _
    calc
      μ.map I.restrict = (μ.map (frestrictLe n)).map (Finset.restrict₂ (π := fun _ : ℕ => SpineStep) hs) := by
        rw [Measure.map_map hm (measurable_frestrictLe n)]
        rfl
      _ = (ν.map (frestrictLe n)).map (Finset.restrict₂ (π := fun _ : ℕ => SpineStep) hs) := by rw [hI n]
      _ = P I := by
        rw [Measure.map_map hm (measurable_frestrictLe n)]
        rfl
  exact hμ.unique hν

end WP.V5.Brownian.BC.FixedStartTail
