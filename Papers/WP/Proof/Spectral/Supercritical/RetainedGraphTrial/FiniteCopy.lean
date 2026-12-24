import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The retained-star coordinates are copied to the ORIGINAL component
set. Unselected components receive the root coordinate. No physical trial,
energy/count or retained-root-leaf conclusion is supplied as a field. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Stage1.RetainedGraphTrial

/-- The unique retained leaf coordinate when present, otherwise the root. -/
def leafCoordinate {I J : Type*} (leaf : J→I) (v : I) : Option J :=
  by
  classical
  exact if h:∃j,leaf j=v then some (Classical.choose h) else none

def retainedCopy {I J : Type*} (leaf : J→I) :
    (Option J→ℂ)→ₗ[ℂ](I→ℂ) :=
  LinearMap.pi (fun v=>LinearMap.proj (leafCoordinate leaf v))

theorem retainedCopy_leaf {I J : Type*} (leaf : J→I) (hinj : Function.Injective leaf)
    (a : Option J→ℂ) (j : J) : retainedCopy leaf a (leaf j)=a (some j) := by
  have h:∃i,leaf i=leaf j:=⟨j,rfl⟩
  have hi : Classical.choose h=j:=hinj (Classical.choose_spec h)
  simp only [retainedCopy,LinearMap.pi_apply,LinearMap.proj_apply,leafCoordinate,dite_eq_left h,hi]

theorem retainedCopy_unselected {I J : Type*} (leaf : J→I) (a : Option J→ℂ)
    (v : I) (hv : ∀j,leaf j≠v) : retainedCopy leaf a v=a none := by
  have h:¬∃j,leaf j=v:=by rintro ⟨j,hj⟩;exact hv j hj
  simp only [retainedCopy,LinearMap.pi_apply,LinearMap.proj_apply,leafCoordinate,dite_eq_right h]

theorem retainedCopy_injective {I J : Type*} (leaf : J→I) (hinj : Function.Injective leaf)
    (root : I) (hroot : ∀j,leaf j≠root) : Function.Injective (retainedCopy leaf) := by
  intro a b hab
  funext j
  cases j with
  | none=>
    simpa only [retainedCopy_unselected leaf a root hroot,retainedCopy_unselected leaf b root hroot]
      using congrFun hab root
  | some j=>
    simpa only [retainedCopy_leaf leaf hinj a j,retainedCopy_leaf leaf hinj b j]
      using congrFun hab (leaf j)

theorem retainedCopy_one {I J : Type*} (leaf : J→I) :
    retainedCopy leaf (fun _=>1)=fun _=>1 := rfl

/-- Exact physical mass: all unselected components share the root value. -/
theorem retainedCopy_mass {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (leaf : J→I) (hinj : Function.Injective leaf)
    (m : I→ℝ) (a : Option J→ℂ) :
    (∑i,m i*‖retainedCopy leaf a i‖^2)=
      (∑i∈(Finset.univ.image leaf)ᶜ,m i)*‖a none‖^2+
        ∑j,m (leaf j)*‖a (some j)‖^2 := by
  classical
  let L:=Finset.univ.image leaf
  rw [←Finset.sum_add_sum_compl L (fun i=>m i*‖retainedCopy leaf a i‖^2)]
  have hsel : (∑i∈L,m i*‖retainedCopy leaf a i‖^2)=
      ∑j,m (leaf j)*‖a (some j)‖^2 := by
    rw [Finset.sum_image (fun i _ j _ hij=>hinj hij)]
    exact Finset.sum_congr rfl (fun j _=>by rw [retainedCopy_leaf leaf hinj])
  have hroot : (∑i∈Lᶜ,m i*‖retainedCopy leaf a i‖^2)=
      (∑i∈Lᶜ,m i)*‖a none‖^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hni : ∀j,leaf j≠i:=by
      intro j hj
      exact (Finset.mem_compl.mp hi) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
    rw [retainedCopy_unselected leaf a i hni]
  rw [hsel,hroot,add_comm]

end WP.V5.Stage1.RetainedGraphTrial
