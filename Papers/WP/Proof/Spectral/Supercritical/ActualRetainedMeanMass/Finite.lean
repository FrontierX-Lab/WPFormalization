import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Vector

noncomputable section
set_option autoImplicit false
universe u
open scoped BigOperators
namespace WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualCoreMean

/-- The root-copying coordinate vector has EXACTLY the collapsed physical
root mass plus the uncontracted leaf masses. -/
theorem collapse_mass_decomposition {I : Type u} [Fintype I] [DecidableEq I]
    (root : I) (V : Finset I) (m : I → ℝ) (a : I → ℂ) :
    (∑i,m i*‖collapseLinearMap root V a i‖^2)=
      (∑i∈V,m i)*‖a root‖^2+∑i∈Vᶜ,m i*‖a i‖^2 := by
  classical
  rw [←Finset.sum_add_sum_compl V (fun i=>m i*‖collapseLinearMap root V a i‖^2)]
  have h1 : (∑i∈V,m i*‖collapseLinearMap root V a i‖^2)=(∑i∈V,m i)*‖a root‖^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi=>by simp only [collapseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,hi,ite_true])
  have h2 : (∑i∈Vᶜ,m i*‖collapseLinearMap root V a i‖^2)=∑i∈Vᶜ,m i*‖a i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [collapseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.mem_compl.mp hi,ite_false]
  rw [h1,h2]

end WP.V5.Stage1.ActualRetainedMeanMass
