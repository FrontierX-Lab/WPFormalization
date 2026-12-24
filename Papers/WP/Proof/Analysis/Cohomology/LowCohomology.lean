import Papers.WP.Proof.Analysis.Cohomology.GlobalPrimitive
import Papers.WP.Proof.Analysis.Cohomology.ConjugateForms

/-! Genuine low-degree de Rham statements on the same projective line.
Real-valued primitives are obtained from actual complex primitives by averaging. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectivePoincare
open ProjectiveDeRham ProjectiveWedge ProjectiveRealCohomology

 theorem global_real_zero_constant (f : atlasForms 0) (hd : atlasDifferential 0 f = 0)
    (hr : conjugateForm 0 f = f) : ∃ r : ℝ, f = constantFunction r := by
  obtain ⟨c, hc⟩ := global_zero_constant f hd
  have him : c.im = 0 := by
    have hh := (conjugateForm_fixed_iff 0 f).mp hr false 0 Fin.elim0
    rw [hc] at hh
    exact hh
  refine ⟨c.re, ?_⟩
  rw [hc, Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)]

 theorem global_real_one_exact (a : atlasForms 1) (hd : atlasDifferential 1 a = 0)
    (hr : conjugateForm 1 a = a) :
    ∃ f : atlasForms 0, conjugateForm 0 f = f ∧ atlasDifferential 0 f = a := by
  obtain ⟨f, hf⟩ := global_one_exact a hd
  refine ⟨(1 / 2 : ℝ) • (f + conjugateForm 0 f), ?_, ?_⟩
  · rw [map_smul, map_add, conjugateForm_involutive]
    congr 1
    exact add_comm _ _
  · rw [map_smul, map_add, ← conjugateForm_differential, hf, hr, ← two_smul ℝ a, smul_smul]
    norm_num

 def closedOneForms : Submodule ℝ (atlasForms 1) := (atlasDifferential 1).ker
 instance : AddCommGroup closedOneForms := closedOneForms.addCommGroup

/-- Exactly those closed actual one-forms with an actual global zero-form primitive. -/
 def exactOneForms : Submodule ℝ closedOneForms :=
  (atlasDifferential 0).range.comap closedOneForms.subtype

 abbrev ProjectiveH1 := closedOneForms ⧸ exactOneForms

 def oneClass : closedOneForms →ₗ[ℝ] ProjectiveH1 := exactOneForms.mkQ

 theorem oneClass_zero (a : closedOneForms) : oneClass a = 0 := by
  change Submodule.Quotient.mk a = 0
  apply (Submodule.Quotient.mk_eq_zero exactOneForms).mpr
  exact global_one_exact a.val a.property

 theorem every_one_class_zero (x : ProjectiveH1) : x = 0 := by
  obtain ⟨a, rfl⟩ := exactOneForms.mkQ_surjective x
  exact oneClass_zero a

 instance : Subsingleton ProjectiveH1 := ⟨fun x y => (every_one_class_zero x).trans (every_one_class_zero y).symm⟩

 theorem constantFunction_injective : Function.Injective constantFunction := by
  intro c d h
  exact congrArg (fun a : atlasForms 0 => scalarCoefficient (a.val false) 0) h

 theorem global_zero_unique_constant (f : atlasForms 0) (hd : atlasDifferential 0 f = 0) :
    ∃! c : ℂ, f = constantFunction c := by
  obtain ⟨c, hc⟩ := global_zero_constant f hd
  exact ⟨c, hc, fun d hd => constantFunction_injective (hd.symm.trans hc)⟩

end WP.Geometry.ProjectivePoincare
