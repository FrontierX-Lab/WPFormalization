import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakOther

/-! Finite products and smooth functions of additional cuff moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem boundary_annihilate (Q B : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (h : ξ ∈ Submodule.span ℝ (otherNormals Q B 0 η 0)) : boundaryFlux Q B η ξ = 0 := by
  simpa only [levelForm, neg_zero, Surgery.one_zero, smul_zero, zero_add, add_zero] using
    level_annihilate Q B 0 η 0 ξ 0 0 h

theorem normals_of_sum {ι : Type} {s : Finset ι} {x : E}
    {f : ι → E → ℝ} {F : ℝ → ℝ} {U : Set (E →L[ℝ] ℝ)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x)
    (hF : DifferentiableAt ℝ F (∑ i ∈ s, f i x))
    (h : ∀ i ∈ s, fderiv ℝ (f i) x ∈ Submodule.span ℝ U) :
    fderiv ℝ (fun y => F (∑ i ∈ s, f i y)) x ∈ Submodule.span ℝ U := by
  let g (y : E) := ∑ i ∈ s, f i y
  have hg : HasFDerivAt g (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  have he : HasFDerivAt (F ∘ g) (deriv F (g x) • ∑ i ∈ s, fderiv ℝ (f i) x) x := by
    have hh := hF.hasDerivAt.hasFDerivAt.comp x hg
    convert! hh using 1
    ext v
    simp [g, mul_comm, Finset.mul_sum]
  change fderiv ℝ (F ∘ g) x ∈ _
  rw [he.fderiv]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ h)

theorem differentiable_product {ι : Type} {s : Finset ι} {x : E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem normals_of_product {ι : Type} {s : Finset ι} {x : E}
    {f : ι → E → ℝ} {U : Set (E →L[ℝ] ℝ)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x)
    (h : ∀ i ∈ s, fderiv ℝ (f i) x ∈ Submodule.span ℝ U) :
    fderiv ℝ (fun y => ∏ i ∈ s, f i y) x ∈ Submodule.span ℝ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have h₁ := hf i (Finset.mem_insert_self i s)
    have h₂ (j) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have h₃ (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have hu : DifferentiableAt ℝ (fun y => ∏ j ∈ s, f j y) x :=
      differentiable_product h₂
    rw [fderiv_fun_mul h₁ hu]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ih h₂ h₃))
      (Submodule.smul_mem _ _ (h i (Finset.mem_insert_self i s)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
