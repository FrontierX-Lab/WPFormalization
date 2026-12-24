import Papers.WP.Proof.Local.ParabolicCut.Ellipticity
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry

/-! Nonidentity nonaxial actual deck elements are genuinely parabolic. The
trace lower bound follows from the proved elliptic fixed point and effective
PSL freeness, so no ordinary nonelliptic theorem is borrowed. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ParabolicCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier
variable (Gamma : SurfaceGroup)
local instance : DiscreteTopology (Deck Gamma) := Gamma.property.1
local instance : IsCancelSMul (Deck Gamma) ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

theorem nonidentity_trace_ge_two (g : Deck Gamma) (hne : g ≠ 1) (A : SL(2, ℝ))
    (hA : (QuotientGroup.mk A : PSL2) = (g : PSL2)) : 2 ≤ |Matrix.trace A.val| := by
  by_contra hlt
  obtain ⟨z, hz⟩ := WP.Geometry.HyperbolicModel.Axial.AxisClassification.exists_fixedPoint_of_abs_trace_lt_two
    A (lt_of_not_ge hlt)
  have hg : g • z = z := by
    change (g : PSL2) • z = z
    rw [← hA, mk_smul]
    exact hz
  exact hne (IsCancelSMul.eq_one_of_smul hg)

theorem nonaxial_fixes_component {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (g : Deck Gamma) (hne : g ≠ 1) (hnot : ¬IsAxial (g : PSL2)) :
    ∃ c : Vertex Gamma cut, componentAction Gamma cut g c = c := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (g : PSL2)
  have hle : |Matrix.trace A.val| ≤ 2 := by
    apply le_of_not_gt
    intro hgt
    apply hnot
    rw [← hA]
    exact (isAxial_mk_iff A).2 hgt
  have htrace := le_antisymm hle (nonidentity_trace_ge_two Gamma g hne A hA)
  exact parabolic_fixes_component Gamma cut g hne ⟨A, hA, htrace⟩

end WP.V5.Local.ParabolicCut
