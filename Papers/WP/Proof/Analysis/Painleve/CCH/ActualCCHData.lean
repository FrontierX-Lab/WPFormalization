import Papers.WP.Proof.External.PainleveAnalyticDefinitions
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCCHLocalData
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCCHParameterLimit
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRealZeroLaplace

/-! Full original CCHData on the single actual slit Borel function and the
actual positive-real parameter, now identified with the selected ray limit.
The original conditional existence module is deliberately not imported. -/
noncomputable section
namespace WP.Analysis.PainleveCCHActual
open WP.External.PainleveAnalytic PainleveBorel PainleveNativeStable

/-- Every original field is supplied for the same actual Borel function,
one joint normalized local witness, and the same actual native parameter. -/
def actualCCHData : CCHData where
  H₀ := slitBorelH
  analytic := slitBorelH_analytic
  S := actualCCHLocalS
  α := actualCCHLocalAlpha
  β := actualCCHLocalBeta
  r := actualCCHLocalRadius
  r_pos := actualCCHLocal_spec.1
  r_small := actualCCHLocal_spec.2.1
  alpha_analytic := actualCCHLocal_spec.2.2.1
  beta_analytic := actualCCHLocal_spec.2.2.2.1
  alpha_one := actualCCHLocal_spec.2.2.2.2.1
  local_form := actualCCHLocal_spec.2.2.2.2.2.2
  fixed_ray_L1 := slitBorelH_fixed_ray_L1
  parameter := actualRealStableParameter
  parameter_limit := WP.Analysis.PainleveCCHActual.parameter_limit
  zero_parameter_sum := actualRealStableParameter_zero_sum

/-- An actual inhabitant of the complete original interface, with no outer
mathematical interface parameter or unproved existence input. -/
theorem actualCCHData_nonempty : Nonempty CCHData := ⟨actualCCHData⟩

theorem actualCCHData_H0 : actualCCHData.H₀ = slitBorelH := rfl

theorem actualCCHData_parameter : actualCCHData.parameter = actualRealStableParameter := rfl

theorem actualCCHData_local_witness :
    actualCCHData.S = actualCCHLocalS ∧ actualCCHData.α = actualCCHLocalAlpha ∧
      actualCCHData.β = actualCCHLocalBeta ∧ actualCCHData.r = actualCCHLocalRadius :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The actual connection coefficient remains symbolic; its nonvanishing
comes from the same proved Borel local form, not a numerical Stokes claim. -/
theorem actualCCHData_S_ne_zero : actualCCHData.S ≠ 0 :=
  actualCCHLocal_spec.2.2.2.2.2.1

end WP.Analysis.PainleveCCHActual
