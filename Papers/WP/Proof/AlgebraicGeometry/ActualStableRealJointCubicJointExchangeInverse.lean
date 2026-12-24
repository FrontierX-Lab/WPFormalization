import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangePath

/-! An inverse branch of a comparison has the reciprocal real Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
  [∀ i, LocallyOfFiniteType (Y i).ground] {P : Pieces Y d} {R : P.Pairs}
local notation "D" => realDiagram R
local notation "V" => RealModel d

theorem inverse_arrow (e : Arrow R) {x : V} (hx : x ∈ (D).overlap e) :
    ∃ ψ : V → V,
      ContDiffAt ℝ ∞ ψ ((D).arrow e x) ∧ ψ ((D).arrow e x) = x ∧
      (fderiv ℝ ((D).arrow e) x).det * (fderiv ℝ ψ ((D).arrow e x)).det = 1 ∧
      Function.Injective (fderiv ℝ ψ ((D).arrow e x)) ∧
      (∀ v, fderiv ℝ ψ ((D).arrow e x) (Area.rotate d v) =
        Area.rotate d (fderiv ℝ ψ ((D).arrow e x) v)) ∧
      ∀ᶠ y in 𝓝 ((D).arrow e x), Transfer.Rel P e.j e.i y (ψ y) := by
  let f := e.homeo
  have h : x ∈ f.source := by rw [show f = e.homeo from rfl, e.homeo_source]; exact hx
  have hg : ContDiffAt ℝ ∞ f.symm (f x) := by
    let a := complexify d
    have hh : a (f x) ∈ e.branch.change.target := by
      change a (a.symm (e.branch.change (a x))) ∈ _
      rw [a.apply_symm_apply]
      exact e.branch.change.map_source hx
    exact a.symm.contDiff.contDiffAt.comp (f x)
      (((e.branch.analytic_inv _ hh).contDiffAt.restrict_scalars ℝ).comp (f x)
        a.contDiff.contDiffAt)
  have hf : DifferentiableAt ℝ f (f.symm (f x)) := by
    rw [f.left_inv h]
    exact (e.derivative h).differentiableAt
  have hfg : ⇑f ∘ f.symm =ᶠ[𝓝 (f x)] id := f.eventually_right_inverse (f.map_source h)
  have hi := hfg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf (hg.differentiableAt (by simp)),f.left_inv h,fderiv_id] at hi
  have hi' (v : V) : fderiv ℝ f x (fderiv ℝ f.symm (f x) v) = v :=
    congrArg (fun L : V →L[ℝ] V => L v) hi
  refine ⟨f.symm,hg,f.left_inv h,?_,Function.LeftInverse.injective hi',?_,?_⟩
  · rw [← LinearMap.det_comp]
    change ((fderiv ℝ f x).comp (fderiv ℝ f.symm (f x))).det = 1
    rw [hi]
    exact LinearMap.det_id
  · intro v
    have hin : Function.Injective (fderiv ℝ f x) :=
      (injective_iff_map_eq_zero _).mpr fun w hw =>
        Classical.byContradiction fun h' => Area.derivative_ne_zero e hx h' hw
    apply hin
    change fderiv ℝ f x (fderiv ℝ f.symm (f x) (Area.rotate d v)) =
      fderiv ℝ f x (Area.rotate d (fderiv ℝ f.symm (f x) v))
    rw [hi',show ∀ w, fderiv ℝ f x (Area.rotate d w) =
      Area.rotate d (fderiv ℝ f x w) from Area.derivative_rotate e hx,hi']
  filter_upwards [f.open_target.mem_nhds (f.map_source h)] with y hy
  have hy' : f.symm y ∈ (D).overlap e := by
    rw [← e.homeo_source]
    exact f.map_target hy
  have he : Transfer.Rel P e.i e.j (f.symm y) (f (f.symm y)) := Transfer.rel_arrow e hy'
  rw [f.right_inv hy] at he
  exact ⟨Groupoid.inv he.some⟩

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
