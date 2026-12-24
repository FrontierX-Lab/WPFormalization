import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Local.WeilPetersson.PeripheralData

/-! Literal PSL geometry; every parabolic sign is retained and no subgroup
SL lift is chosen. Only one-element matrix representatives are used. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.FN

lemma axis_isAxial {Gamma : SurfaceGroup} (a : PSLAxis Gamma) : IsAxial (a.deck : PSL2) :=
  ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩

lemma isAxial_conjugate {g : PSL2} (hg : IsAxial g) (b : PSL2) : IsAxial (b*g*b⁻¹) := by
  obtain ⟨a,ha,P,hP,ht⟩ := hg
  refine ⟨fun t => b • a t,(isometry_smul ℍ b).comp ha,P,hP,?_⟩
  intro t
  simp only [mul_smul,inv_smul_smul,ht]

lemma isAxial_inv {g : PSL2} (hg : IsAxial g) : IsAxial g⁻¹ := by
  obtain ⟨a,ha,P,hP,ht⟩ := hg
  refine ⟨fun t => a (-t),ha.comp isometry_neg,P,hP,?_⟩
  intro t
  have hh := congrArg (fun z : ℍ => g⁻¹ • z) (ht (-t-P))
  have he : -t-P+P = -t := by ring
  rw [he] at hh
  simp only [inv_smul_smul] at hh
  calc
    g⁻¹ • a (-t) = a (-t-P) := hh.symm
    _ = a (-(t+P)) := by congr 1; ring

lemma parabolic_not_axial {g : PSL2} (hg : IsParabolicPSL g) : ¬IsAxial g := by
  obtain ⟨A,rfl,hA⟩ := hg
  have hd : (Matrix.trace A.val)^2 - 4 = 0 := by
    simpa only [Matrix.discr_fin_two,A.property,mul_one] using hA.2
  intro hax
  have hh := (isAxial_mk_iff A).mp hax
  nlinarith [sq_abs (Matrix.trace A.val)]

end WP.V5.Local.CuspLabels
