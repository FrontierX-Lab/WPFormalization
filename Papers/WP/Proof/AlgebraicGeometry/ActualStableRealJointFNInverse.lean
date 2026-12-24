import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNOpen

/-! Inverse branches from local differentiability and the physical twist contraction test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {Q : Type}
  {D : Set (RealModel (WP.dimension g n))}
  {p π : RealModel (WP.dimension g n) → Q}
  {α : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2}

def RegularAt (g n : ℕ) (f : RealModel (WP.dimension g n) → RealModel (WP.dimension g n))
    (β : Alt (WP.dimension g n) 2) (y : RealModel (WP.dimension g n)) : Prop :=
  ∃ A : RealModel (WP.dimension g n) ≃L[ℝ] RealModel (WP.dimension g n),
    HasStrictFDerivAt f A.toContinuousLinearMap y ∧
    Contractions g n β A.symm.toContinuousLinearMap ∧ 0 ≤ liouville β

theorem inverse_branch (f : V → V) {U : Set V}
    (hU : IsOpen U) (e : OpenPartialHomeomorph V V) (he : ⇑e = f) (hs : U ⊆ e.source)
    (h : ∀ y ∈ U, f y ∈ D ∧ π y = p (f y) ∧ RegularAt g n f (α y) y) :
    ∃ B : Branch D p π, B.target = U ∧ ∀ x ∈ B.source,
      f (B.lift x) = x ∧ Contractions g n (α (B.lift x)) (B.deriv x) ∧
        0 ≤ liouville (α (B.lift x)) := by
  subst f
  let S := e.target ∩ e.symm ⁻¹' U
  have hd (x : V) (hx : x ∈ S) :
      HasFDerivAt e.symm (fderiv ℝ e.symm x) x ∧
      Contractions g n (α (e.symm x)) (fderiv ℝ e.symm x) ∧
      0 ≤ liouville (α (e.symm x)) := by
    obtain ⟨A,hA,hc,hl⟩ := (h _ hx.2).2.2
    have hi := (e.hasStrictFDerivAt_symm (f' := A) hx.1 hA).hasFDerivAt
    rw [hi.fderiv]
    exact ⟨hi,hc,hl⟩
  let B : Branch D p π :=
    { source := S
      inside := fun x hx => (e.right_inv hx.1) ▸ (h _ hx.2).1
      measurable := (e.isOpen_inter_preimage_symm hU).measurableSet
      lift := e.symm
      deriv := fderiv ℝ e.symm
      smooth := fun x hx => (hd x hx).1.hasFDerivWithinAt
      inj := e.symm.injOn.mono inter_subset_left
      projects := fun x hx => (h _ hx.2).2.1.trans (congrArg p (e.right_inv hx.1)) }
  refine ⟨B,?_,fun x hx => ⟨e.right_inv hx.1,(hd x hx).2⟩⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  intro hy
  have h₁ := e.left_inv (hs hy)
  exact ⟨e y,⟨e.map_source (hs hy),show e.symm (e y) ∈ U by rw [h₁]; exact hy⟩,h₁⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
