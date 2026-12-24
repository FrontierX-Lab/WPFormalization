import Papers.WP.Proof.Analysis.Cohomology.ProjectiveDualNumbers

/-! The full actual real de Rham ring, including degree-one representatives,
is naturally isomorphic to its original even cup ring. The surjectivity proof
uses actual global primitives on the same projective line. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveCohomologyComputation
open ProjectiveDeRham ProjectiveWedge ProjectiveRealCohomology ProjectivePoincare
open Cohomology.ParityDifferential

 abbrev RealProjectiveCohomology := realProjectiveDGA.CohomologyRing

 instance (priority := 2000) : Ring RealProjectiveCohomology := Ideal.Quotient.ring realProjectiveDGA.boundaries
 instance (priority := 2000) : Semiring RealProjectiveCohomology := (Ideal.Quotient.ring realProjectiveDGA.boundaries).toSemiring
 instance (priority := 2000) : Algebra ℝ RealProjectiveCohomology := Ideal.Quotient.algebra ℝ (I := realProjectiveDGA.boundaries)
 instance (priority := 2000) : Module ℝ RealProjectiveCohomology := Algebra.toModule

 def closedEvenPart (a : realProjectiveDGA.cycles) : realProjectiveDGA.evenCycles :=
  ⟨⟨(a.val.val.1, 0, a.val.val.2.2), by
    change (conjugateForm 0 a.val.val.1, conjugateForm 1 0,
      conjugateForm 2 a.val.val.2.2) = (a.val.val.1, 0, a.val.val.2.2)
    have h0 : conjugateForm 0 a.val.val.1 = a.val.val.1 := congrArg (fun w : TotalForm => w.1) (real_total_fixed a.val)
    have h2 : conjugateForm 2 a.val.val.2.2 = a.val.val.2.2 := congrArg (fun w : TotalForm => w.2.2) (real_total_fixed a.val)
    rw [map_zero, h0, h2]⟩, by
    constructor
    · apply Subtype.ext
      have hd := congrArg (fun w : RealTotalForm => w.val.2.1) a.property
      change atlasDifferential 0 a.val.val.1 = 0 at hd
      change (0, atlasDifferential 0 a.val.val.1, atlasDifferential 1 0) = (0, 0, 0)
      rw [hd, map_zero]
    · apply Subtype.ext
      change (a.val.val.1, -(0 : atlasForms 1), a.val.val.2.2) = (a.val.val.1, 0, a.val.val.2.2)
      rw [neg_zero]⟩

 theorem closed_class_eq_even (a : realProjectiveDGA.cycles) :
    realProjectiveDGA.classMap a =
      realProjectiveDGA.evenToTotal (realProjectiveDGA.evenClassMap (closedEvenPart a)) := by
  rw [evenToTotal_mk]
  apply (realProjectiveDGA.classMap_eq_iff _ _).mpr
  have hd := congrArg (fun w : RealTotalForm => w.val.2.2) a.property
  change atlasDifferential 1 a.val.val.2.1 = 0 at hd
  have hr := congrArg (fun w : TotalForm => w.2.1) (real_total_fixed a.val)
  obtain ⟨f, hfreal, hf⟩ := global_real_one_exact a.val.val.2.1 hd hr
  refine ⟨⟨(f, 0, 0), ?_⟩, ?_⟩
  · change (conjugateForm 0 f, conjugateForm 1 0, conjugateForm 2 0) = (f, 0, 0)
    rw [hfreal, map_zero, map_zero]
  · apply Subtype.ext
    change (0, atlasDifferential 0 f, atlasDifferential 1 0) =
      (a.val.val.1 - a.val.val.1, a.val.val.2.1 - 0, a.val.val.2.2 - a.val.val.2.2)
    rw [hf, map_zero, sub_self, sub_zero, sub_self]

 theorem realEvenToTotal_bijective : Function.Bijective realProjectiveDGA.evenToTotal := by
  refine ⟨realProjectiveDGA.evenToTotal_injective, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := realProjectiveDGA.classMap_surjective x
  exact ⟨realProjectiveDGA.evenClassMap (closedEvenPart a), (closed_class_eq_even a).symm⟩

/-- The natural inclusion, with its now-proved inverse on the actual total quotient. -/
 def realEvenTotalEquiv : RealProjectiveEvenCohomology ≃ₐ[ℝ] RealProjectiveCohomology :=
  AlgEquiv.ofBijective realProjectiveDGA.evenToTotal realEvenToTotal_bijective

 theorem realEvenTotalEquiv_apply (x : RealProjectiveEvenCohomology) :
    realEvenTotalEquiv x = realProjectiveDGA.evenToTotal x := rfl

/-- The full original real de Rham quotient ring, with its genuine product,
has the algebra of dual numbers; its curvature generator is unchanged. -/
 def realProjectiveDualNumberEquiv : RealProjectiveCohomology ≃ₐ[ℝ] DualNumber ℝ :=
  realEvenTotalEquiv.symm.trans realEvenDualNumberEquiv

 theorem realProjectiveDualNumberEquiv_curvature :
    realProjectiveDualNumberEquiv (realProjectiveDGA.evenToTotal realCurvatureClass) =
      DualNumber.eps := by
  change realEvenDualNumberEquiv (realEvenTotalEquiv.symm (realEvenTotalEquiv realCurvatureClass)) = _
  rw [realEvenTotalEquiv.symm_apply_apply, realEvenDualNumberEquiv_curvature]

 theorem realProjectiveDualNumberEquiv_one :
    realProjectiveDualNumberEquiv 1 = 1 := by
  change realEvenDualNumberEquiv (realEvenTotalEquiv.symm (realEvenTotalEquiv 1)) = 1
  rw [realEvenTotalEquiv.symm_apply_apply, map_one]

end WP.Geometry.ProjectiveCohomologyComputation
