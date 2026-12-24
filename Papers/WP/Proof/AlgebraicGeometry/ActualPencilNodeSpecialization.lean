import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeArtinQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameCoordinates

/-! Projection fibres of the original homogeneous pencil, in the actual table coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u
local notation "R" => actualPositivePowerPencilCoordinate O u

open PencilLift Table

theorem pole_shift (hu : ∀ i j, IsUnit (u i j)) (s t : L 1) (hc : D s ⊔ D t = ⊤) (x : K) :
    ∃ z : L 1, D s ⊔ D z = ⊤ ∧
      R s z = R s t - affineGroundConstants p (D s) x := by
  have hz : e 1 t - algebraMap K A x * e 1 s ∈ G 1 := by
    rw [← Algebra.smul_def]
    exact (G 1).sub_mem ⟨t,rfl⟩ ((G 1).smul_mem _ ⟨s,rfl⟩)
  rw [actualAffineSectionRing_grade_eq_range] at hz
  obtain ⟨z,hz⟩ := hz
  refine ⟨z,top_unique ?_, ?_⟩
  · intro y _
    by_cases h : y ∈ D s
    · exact Or.inl h
    have h' : y ∈ D t := (show y ∈ D s ⊔ D t from hc.symm ▸ Opens.mem_top _).resolve_left h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h'
    have hi' : y ∈ O i := (frameOpen O u t i hi).2
    apply Or.inr
    apply (evalAt_unit_iff p O u y i hi' hu z).mp
    rw [hz, map_sub, map_mul]
    exact unit_sub_of_nonunit ((evalAt_unit_iff p O u y i hi' hu t).mpr h')
      (Ideal.mul_mem_left _ _ (fun he => h ((evalAt_unit_iff p O u y i hi' hu s).mp he)))
  · apply onWindow_ext O u s
    intro i
    apply (denominator_unit p O u s i).mul_right_cancel
    rw [ratio_window, map_sub, sub_mul, ratio_window, hz, map_sub, map_mul, chart_scalar]

set_option maxHeartbeats 1200000 in
-- The specialization is computed with the basis on the denominator chart.
theorem projected_powers [IsAlgClosed K] [CharZero K] [LocallyOfFiniteType p]
    [IsLocallyNoetherian X] (hu : ∀ i j, IsUnit (u i j))
    (s t : L 1) (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    (ha : Params p O u s) {m r : ℕ}
    (B : AffineFrame p (fromSections O u hu s t hs ht hc) (weight m r) none) (x : K) :
    Nonempty (PowerBasis K (Carrier (B.good rfl)
      (MvPolynomial.eval (fun i : Bool => if i then 1 else x)))) := by
  let _ := (affineGroundConstants p (D t)).hom.toAlgebra
  obtain ⟨a⟩ := chart_V B rfl x
  obtain ⟨φ, hφ, hf, _⟩ := specialization_surjective (R t s) x
  refine ha.powerBasis p O u hu t ht (a.symm.toRingEquiv.toRingHom.comp φ)
    (a.symm.surjective.comp hφ) x ?_
  exact (congrArg a.symm hf).trans (a.symm.commutes x)

theorem projected_pole (hu : ∀ i j, IsUnit (u i j))
    (s t : L 1) (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    {m r : ℕ} (B : AffineFrame p (fromSections O u hu s t hs ht hc) (weight m r) none)
    (h : letI := (affineGroundConstants p (D s)).hom.toAlgebra
         _root_.IsReduced (specialization K (R s t) 0)) :
    _root_.IsReduced (Carrier (B.good rfl)
      (MvPolynomial.eval (fun i : Bool => if i then (0 : K) else 1))) := by
  let _ := (affineGroundConstants p (D s)).hom.toAlgebra
  let _ := (affineGroundConstants p (fromSections O u hu s t hs ht hc).U).hom.toAlgebra
  obtain ⟨a⟩ := chart_U B rfl 0
  let _ : _root_.IsReduced
      (specialization K (fromSections O u hu s t hs ht hc).g 0) := h
  exact isReduced_of_injective a a.injective

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
