import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SymplecticCoordinateVolume
import Mathlib.MeasureTheory.Group.Prod

/-! Changing twist origins on the same actual pants decomposition preserves the
full marked Fenchel–Nielsen measure. The origin shift is only measurable. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter Function Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Statements

private theorem measurePreserving_fibre_add {X E : Type*} [MeasurableSpace X]
    [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ : Measure X) (ν : Measure E) [SFinite ν] [Measure.IsAddRightInvariant ν]
    (s : X → E) (hs : Measurable s) :
    MeasurePreserving (fun p : X × E => (p.1,p.2 + s p.1)) (μ.prod ν) (μ.prod ν) := by
  let f : X × E → X × E := fun p => (p.1,p.2 + s p.1)
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.add (hs.comp measurable_fst))
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hf hT,Measure.prod_apply (hf hT),Measure.prod_apply hT]
  apply lintegral_congr
  intro x
  have hSection : MeasurableSet (Prod.mk x ⁻¹' T) := measurable_prodMk_left hT
  have hp := measurePreserving_add_right ν (s x)
  have h := congrArg (fun m : Measure E => m (Prod.mk x ⁻¹' T)) hp.map_eq
  rwa [Measure.map_apply hp.measurable hSection] at h

/-- Simultaneous preservation of the translations in common cuff twists
reduces the full measure change to the remaining coordinates. -/
theorem measurePreserving_of_common_twist_covariance
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ₀ : Measure X) (μ₁ : Measure Y) (ν : Measure E) [SFinite μ₀] [SFinite μ₁] [SFinite ν] [Measure.IsAddRightInvariant ν]
    (F : X × E → Y × E) (hF : Measurable F)
    (hCov : ∀ x s t, F (x,s+t) = ((F (x,s)).1,(F (x,s)).2+t))
    (hBase : MeasurePreserving (fun x => (F (x,0)).1) μ₀ μ₁) :
    MeasurePreserving F (μ₀.prod ν) (μ₁.prod ν) := by
  let s := fun x => (F (x,0)).2
  have hs : Measurable s := (hF.comp (measurable_id.prodMk measurable_const)).snd
  have hS := measurePreserving_fibre_add μ₀ ν s hs
  have hP := hBase.prod (MeasurePreserving.id ν)
  have h := hP.comp hS
  have hEq : F = (Prod.map (fun x => (F (x,0)).1) id) ∘
      (fun p : X × E => (p.1,p.2+s p.1)) := by
    funext p
    obtain ⟨x,t⟩ := p
    change F (x,t) = ((F (x,0)).1,t + (F (x,0)).2)
    simpa only [zero_add,add_comm t] using hCov x 0 t
  rw [hEq]
  exact h

/-- Translating each of the finitely many common cuff twists suffices for
the full transport, even when their origins depend measurably on the
remaining coordinates. -/
theorem measurePreserving_of_common_cuff_twist_covariance
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
    (μ₀ : Measure X) (μ₁ : Measure Y) [SFinite μ₀] [SFinite μ₁]
    (F : X × (ι → ℝ) → Y × (ι → ℝ)) (hF : Measurable F)
    (hCov : ∀ x s (i : ι) t,
      F (x,s + Pi.single i t) = ((F (x,s)).1,(F (x,s)).2 + Pi.single i t))
    (hBase : MeasurePreserving (fun x => (F (x,0)).1) μ₀ μ₁) :
    MeasurePreserving F (μ₀.prod volume) (μ₁.prod volume) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ι → ℝ)) := isAddHaarMeasure_volume_pi _
  refine measurePreserving_of_common_twist_covariance μ₀ μ₁ volume F hF ?_ hBase
  intro x s t
  let v (I : Finset ι) : ι → ℝ := ∑ i ∈ I, Pi.single i (t i)
  have hPartial (I : Finset ι) : F (x,s + v I) = ((F (x,s)).1,(F (x,s)).2 + v I) := by
    induction I using Finset.induction_on with
    | empty => simp [v]
    | @insert i I hi ih =>
      have he : v (insert i I) = v I + Pi.single i (t i) := by
        simp [v,Finset.sum_insert hi,add_comm]
      rw [he,← add_assoc,hCov,ih]
      exact Prod.ext rfl (add_assoc _ _ _)
  have hUniv : v Finset.univ = t := by
    funext j
    simp [v,Finset.sum_apply,Pi.single_apply]
  exact hUniv ▸ hPartial Finset.univ

private abbrev TwistVector (g n : ℕ) := Fin (pantsDimension g n) → ℝ

private def positiveLengthDomain (g n : ℕ) : Set (TwistVector g n) :=
  {l | ∀ i, 0 < l i}

private theorem positiveLengthDomain_measurable (g n : ℕ) :
    MeasurableSet (positiveLengthDomain g n) := by
  unfold positiveLengthDomain
  simp only [ofPred_forall]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)).measurableSet

theorem positiveCoordinateMeasure_preserved_of_twist_origin {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n)
    (s : TwistVector g n → TwistVector g n) (hs : Measurable s)
    (hf : ∀ p : PositiveFNDomain g n, (f p).val = (p.val.1,p.val.2+s p.val.1)) :
    MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let U := positiveLengthDomain g n
  let E := TwistVector g n
  let ν : Measure E := volume
  let S : E × E → E × E := fun p => (p.1,p.2+s p.1)
  have hU : fnPositiveCone g n = U ×ˢ (univ : Set E) := by
    ext p
    exact ⟨fun h => ⟨h,mem_univ _⟩,And.left⟩
  let : Measure.IsAddHaarMeasure ν := isAddHaarMeasure_volume_pi _
  have hM : MeasurePreserving S (ν.prod ν |>.restrict (fnPositiveCone g n))
      (ν.prod ν |>.restrict (fnPositiveCone g n)) := by
    rw [hU,← Measure.restrict_prod_eq_prod_univ]
    exact measurePreserving_fibre_add (ν.restrict U) ν s hs
  have hVal := positiveCoordinateMeasure_map g n
  let e := MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet
  have hComp : (Subtype.val : PositiveFNDomain g n → E × E) ∘ f = S ∘ Subtype.val :=
    funext hf
  refine ⟨f.continuous.measurable,?_⟩
  apply e.map_injective
  rw [Measure.map_map e.measurable f.continuous.measurable,hComp,
    ← Measure.map_map hM.measurable e.measurable,hVal]
  exact hM.map_eq

private def shiftTwist {g n : ℕ} (p : PositiveFNDomain g n)
    (i : Fin (pantsDimension g n)) (t : ℝ) : PositiveFNDomain g n :=
  ⟨(p.val.1,fun j => p.val.2 j + if j = i then t else 0),p.property⟩

/-- The measurable shift between two actual charts for the same cut family is
determined by its value on the zero-twist section. No choice of differentiable
or symplectically normalized twist origins is needed. -/
theorem bordered_chart_change_is_twist_origin {R : CofiniteSurfaceGroup} {g n : ℕ}
    {P : PeripheralSystem R.val n} {D : ReferencePants R P g} {L : Fin n → ℝ}
    (C₀ C₁ : BorderedWP.ClassicalFNCoordinates D L) :
    ∃ s : TwistVector g n → TwistVector g n, Measurable s ∧
      ∀ p : PositiveFNDomain g n, (C₁.chart (C₀.chart.symm p)).val =
        (p.val.1,p.val.2+s p.val.1) := by
  classical
  let F := C₀.chart.symm.trans C₁.chart
  have hLength (p : PositiveFNDomain g n) : (F p).val.1 = p.val.1 := by
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
      change Quot.mk _ rho = C₀.chart.symm p at hrho
      rw [BorderedWP.toMarkedClass,hrho,C₀.chart.apply_symm_apply]
    funext i
    change (C₁.chart (C₀.chart.symm p)).val.1 i = p.val.1 i
    rw [← hP,C₀.chart.symm_apply_apply,C₀.actualLength,C₁.actualLength]
  have hTwist (p : PositiveFNDomain g n) (i : Fin (pantsDimension g n)) (t : ℝ) :
      F (shiftTwist p i t) = shiftTwist (F p) i t := by
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
      change Quot.mk _ rho = C₀.chart.symm p at hrho
      rw [BorderedWP.toMarkedClass,hrho,C₀.chart.apply_symm_apply]
    obtain ⟨tau,hτ,_⟩ := C₀.physicalTwists rho i t
    have h₀ : C₀.chart (BorderedWP.toMarkedClass tau) = shiftTwist p i t := by
      apply Subtype.ext
      rw [C₀.actualTwist rho tau _ _ hτ,hP]
      rfl
    have h₁ : C₁.chart (BorderedWP.toMarkedClass tau) =
        shiftTwist (C₁.chart (BorderedWP.toMarkedClass rho)) i t :=
      Subtype.ext (C₁.actualTwist rho tau _ _ hτ)
    change C₁.chart (C₀.chart.symm (shiftTwist p i t)) =
      shiftTwist (C₁.chart (C₀.chart.symm p)) i t
    rw [← h₀,← hP,C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply,h₁]
  let shift (p : PositiveFNDomain g n) : TwistVector g n := (F p).val.2-p.val.2
  have hShift (p : PositiveFNDomain g n) (i : Fin (pantsDimension g n)) (t : ℝ) :
      shift (shiftTwist p i t) = shift p := by
    funext j
    change (F (shiftTwist p i t)).val.2 j - (shiftTwist p i t).val.2 j =
      (F p).val.2 j - p.val.2 j
    rw [hTwist]
    change ((F p).val.2 j + (if j = i then t else 0)) -
      (p.val.2 j + (if j = i then t else 0)) = (F p).val.2 j - p.val.2 j
    ring
  let e₀ (l : positiveLengthDomain g n) : PositiveFNDomain g n :=
    ⟨(l.val,0),l.property⟩
  let s₀ := shift ∘ e₀
  have he₀ : Continuous e₀ :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hs₀ : Measurable s₀ := by
    have hC : Continuous shift :=
      (continuous_snd.comp (continuous_subtype_val.comp F.continuous)).sub
        (continuous_snd.comp continuous_subtype_val)
    exact (hC.comp he₀).measurable
  obtain ⟨s,hs,hsExt⟩ :=
    (MeasurableEmbedding.subtype_coe (positiveLengthDomain_measurable g n)).exists_measurable_extend
      hs₀ (fun _ => ⟨0⟩)
  refine ⟨s,hs,fun p => Prod.ext (hLength p) ?_⟩
  let pI (I : Finset (Fin (pantsDimension g n))) : PositiveFNDomain g n :=
    ⟨(p.val.1,fun j => if j ∈ I then p.val.2 j else 0),p.property⟩
  have hPartial (I : Finset (Fin (pantsDimension g n))) :
      shift (pI I) = shift (e₀ ⟨p.val.1,p.property⟩) := by
    induction I using Finset.induction_on with
    | empty =>
      congr 1
    | @insert i I hi ih =>
      have h : pI (insert i I) = shiftTwist (pI I) i (p.val.2 i) := by
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        funext j
        change (if j ∈ insert i I then p.val.2 j else 0) =
          (if j ∈ I then p.val.2 j else 0) + if j = i then p.val.2 i else 0
        by_cases hj : j = i
        · subst j
          simp [hi]
        · simp [Finset.mem_insert,hj]
      rw [h,hShift,ih]
  have hUniv : pI Finset.univ = p := by
    apply Subtype.ext
    exact Prod.ext rfl (funext fun j => by simp only [pI,Finset.mem_univ,ite_true])
  have hEq : shift p = s p.val.1 := by
    have he := hPartial Finset.univ
    rw [hUniv] at he
    exact he.trans (congrFun hsExt ⟨p.val.1,p.property⟩).symm
  change (F p).val.2 = p.val.2+s p.val.1
  rw [← hEq]
  funext i
  change (F p).val.2 i = p.val.2 i + ((F p).val.2 i - p.val.2 i)
  ring

theorem actual_bordered_markedFNMeasure_independent_twist_origin
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    (C₀ C₁ : BorderedWP.ClassicalFNCoordinates D L) :
    BorderedWP.markedFNMeasure C₀ = BorderedWP.markedFNMeasure C₁ := by
  obtain ⟨s,hs,hForm⟩ := bordered_chart_change_is_twist_origin C₀ C₁
  have h := positiveCoordinateMeasure_preserved_of_twist_origin
    (C₀.chart.symm.trans C₁.chart) s hs hForm
  have hMarked := bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving
    C₀ C₁ (Homeomorph.refl _) h
  simpa only [Homeomorph.refl_apply,Measure.map_id] using hMarked.map_eq

#print axioms actual_bordered_markedFNMeasure_independent_twist_origin
#print axioms measurePreserving_of_common_cuff_twist_covariance

end WP.V5.BoundaryRelabelProposal
