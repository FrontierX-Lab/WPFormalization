import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Mean

noncomputable section
set_option autoImplicit false
universe u v
open MeasureTheory Set
open scoped BigOperators
namespace WP.V5.Stage1.ActualCoreMean

variable {I : Type u} {X : I → Type v} [∀i,MeasurableSpace (X i)]
    (mu : ∀i,Measure (X i)) [∀i,IsFiniteMeasure (mu i)]

/-- All actual component averages are taken on their own SAME measures. -/
def meanFamilyMap : (∀i,Lp ℂ 2 (mu i)) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun i=>(meanLinearMap (mu i)).comp (LinearMap.proj i)

theorem meanFamilyMap_apply (u : ∀i,Lp ℂ 2 (mu i)) (i : I) :
    meanFamilyMap mu u i=⨍ x,u i x ∂mu i := rfl

theorem meanFamily_mass_jensen [Fintype I] (u : ∀i,Lp ℂ 2 (mu i)) :
    (∑i,(mu i).real univ*‖meanFamilyMap mu u i‖^2)≤
      ∑i,∫ x,‖u i x‖^2 ∂mu i := by
  apply Finset.sum_le_sum
  intro i _
  exact mean_mass_jensen (mu i) (u i) (Lp.memLp (u i))

/-- Keep the root mean and every retained leaf mean, without any desired
energy, injectivity or eigenvalue comparison as a field. -/
def rootLeafLinearMap {J : Type*} (root : I) (leaf : J → I) :
    (I → ℂ) →ₗ[ℂ] (Option J → ℂ) where
  toFun a j := match j with | none=>a root | some e=>a (leaf e)
  map_add' a b := by ext j;cases j <;> rfl
  map_smul' c a := by ext j;cases j <;> rfl

/-- The source contraction copies the root coordinate on exactly V. -/
def collapseLinearMap [DecidableEq I] (root : I) (V : Finset I) :
    (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun a i := if i∈V then a root else a i
  map_add' a b := by ext i;by_cases h:i∈V <;> simp [h]
  map_smul' c a := by ext i;by_cases h:i∈V <;> simp [h]

/-- Exact weighted squared distance used before the source norm triangle
inequality. No extra factor is introduced for complex means. -/
theorem collapse_weighted_distance [Fintype I] [DecidableEq I]
    (root : I) (V : Finset I) (m : I → ℝ) (a : I → ℂ) :
    (∑i,m i*‖a i-collapseLinearMap root V a i‖^2)=
      ∑i∈V,m i*‖a i-a root‖^2 := by
  classical
  calc
    _=∑i : I,if i∈V then m i*‖a i-a root‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h:i∈V <;> simp [collapseLinearMap,h]
    _=_ := by simp only [←Finset.sum_filter];simp

end WP.V5.Stage1.ActualCoreMean
