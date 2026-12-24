import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCommonCuffMeasure
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates

/-! The original cusped FN charts identify the same genuine physical twists.
Changing their origins by a length-dependent shift preserves the actual marked measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

/-- The actual physical twist of the original marked cusp surface. -/
def actualMarkedPhysicalTwist (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension g n))
    (x : MarkedClass P) (t : ℝ) : MarkedClass P :=
  F.chart.symm (borderedFNTwistCoordinate i (F.chart x) t)

/-- The coordinate action is the one fixed by the actual physical relation
on original marked representations. -/
theorem actual_marked_physical_twist_eq_of_relation (F : ClassicalFNCoordinates D)
    (i : Fin (pantsDimension g n)) (ρ σ : MarkedRepresentation P) (t : ℝ)
    (hRel : PhysicalTwistRelation D i ρ σ t) :
    actualMarkedPhysicalTwist F i (toMarkedClass ρ) t = toMarkedClass σ := by
  apply F.chart.injective
  rw [actualMarkedPhysicalTwist,F.chart.apply_symm_apply]
  exact (Subtype.ext (F.actualTwist ρ σ i t hRel)).symm

/-- The physical actions on the original marked surfaces are jointly continuous. -/
theorem actual_marked_physical_twist_continuous (F : ClassicalFNCoordinates D)
    (i : Fin (pantsDimension g n)) :
    Continuous (fun p : MarkedClass P × ℝ => actualMarkedPhysicalTwist F i p.1 p.2) := by
  apply F.chart.symm.continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun p : MarkedClass P × ℝ => ((F.chart p.1).val.1,
    fun j => (F.chart p.1).val.2 j + if j = i then p.2 else 0))
  apply ((continuous_fst.comp continuous_subtype_val).comp
    (F.chart.continuous.comp continuous_fst)).prodMk
  apply continuous_pi
  intro j
  apply ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val) |>.comp
    (F.chart.continuous.comp continuous_fst)).add
  by_cases he : j = i
  · simpa only [ite_eq_left he] using
      (continuous_snd : Continuous (Prod.snd : MarkedClass P × ℝ → ℝ))
  · simpa only [ite_eq_right he] using
      (continuous_const : Continuous (fun _ : MarkedClass P × ℝ => (0 : ℝ)))

/-- All the actual cuff twists commute on the original marked cusp moduli. -/
theorem actual_marked_physical_twists_commute (F : ClassicalFNCoordinates D)
    (i j : Fin (pantsDimension g n)) (x : MarkedClass P) (s t : ℝ) :
    actualMarkedPhysicalTwist F j (actualMarkedPhysicalTwist F i x s) t =
      actualMarkedPhysicalTwist F i (actualMarkedPhysicalTwist F j x t) s := by
  unfold actualMarkedPhysicalTwist
  simp only [F.chart.apply_symm_apply]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl (funext fun k => ?_)
  change (F.chart x).val.2 k + (if k = i then s else 0) + (if k = j then t else 0) =
    (F.chart x).val.2 k + (if k = j then t else 0) + (if k = i then s else 0)
  ring

/-- Genuine ordinary charts of the same pants decomposition have exactly
the same original marked FN measure, with no differentiability assumption
on the length-dependent twist origin. -/
theorem actual_marked_fn_measure_independent_twist_origin
    (C₀ C₁ : ClassicalFNCoordinates D) : markedFNMeasure C₀ = markedFNMeasure C₁ := by
  let F := C₀.chart.symm.trans C₁.chart
  have hL (p : PositiveFNDomain g n) : (F p).val.1 = p.val.1 := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (toMarkedClass ρ) = p := by
      change Quot.mk _ ρ = C₀.chart.symm p at hρ
      rw [toMarkedClass,hρ,C₀.chart.apply_symm_apply]
    funext j
    change (C₁.chart (C₀.chart.symm p)).val.1 j = p.val.1 j
    rw [←hP,C₀.chart.symm_apply_apply,C₀.actualLength,C₁.actualLength]
  have ht (p : PositiveFNDomain g n) (i : Fin (pantsDimension g n)) (t : ℝ) :
      F (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (F p) t := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (toMarkedClass ρ) = p := by
      change Quot.mk _ ρ = C₀.chart.symm p at hρ
      rw [toMarkedClass,hρ,C₀.chart.apply_symm_apply]
    obtain ⟨σ,hRel,_⟩ := C₀.physicalTwists ρ i t
    have h₀ : C₀.chart (toMarkedClass σ) = borderedFNTwistCoordinate i p t := by
      apply Subtype.ext
      rw [C₀.actualTwist ρ σ i t hRel,hP]
      rfl
    have h₁ : C₁.chart (toMarkedClass σ) =
        borderedFNTwistCoordinate i (C₁.chart (toMarkedClass ρ)) t :=
      Subtype.ext (C₁.actualTwist ρ σ i t hRel)
    change C₁.chart (C₀.chart.symm (borderedFNTwistCoordinate i p t)) =
      borderedFNTwistCoordinate i (C₁.chart (C₀.chart.symm p)) t
    rw [←h₀,←hP,C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply,h₁]
  have hM := positiveCoordinateMeasure_preserved_of_all_cuff_twists F hL ht
  have hF : (C₀.chart.symm : PositiveFNDomain g n → MarkedClass P) = C₁.chart.symm ∘ F := by
    funext p
    exact (C₁.chart.symm_apply_apply (C₀.chart.symm p)).symm
  unfold markedFNMeasure
  rw [hF,←Measure.map_map C₁.chart.symm.continuous.measurable hM.measurable,hM.map_eq]

end WP.V5.Brownian.BC
