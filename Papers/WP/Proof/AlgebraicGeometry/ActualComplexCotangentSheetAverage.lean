import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCollisionVanishing

/-! Smooth averaging of a scalar cotangent section over the supported comparison sheets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n d N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) (p : Fin n) (u : Cutoff P) (i : Index Y)


variable (v : Model d → ℂ)

/-- Transport the coefficient on the target chart back to the initial marked line. -/
def summand (a : Values R i u.target) : ℂ :=
  (u.weight a.1 : ℂ) * v a.1 / factor R i u.target p a.2

def sheets (x : Model d) : ℂ :=
  ∑ᶠ a : Fibre R i u.target x u.support, summand R p u i v a.val

theorem sheets_smooth (hv : ContDiffOn ℝ ∞ v (P u.target).coordinates.domain) :
    ContDiffOn ℝ ∞ (sheets R p u i v) (P i).coordinates.domain := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hproj (L : ℂ →L[ℝ] ℝ) : ContDiffAt ℝ ∞ (fun z => L (sheets R p u i v z)) x := by
    have he : (fun z => L (sheets R p u i v z)) =ᶠ[𝓝 x]
        trace R i u.target u.support (fun a => L (summand R p u i v a)) := by
      filter_upwards [(P i).coordinates.isOpen.mem_nhds hx] with y hy
      let _ := fibre_finite R hy u.compact u.inside
      let _ := Fintype.ofFinite (Fibre R i u.target y u.support)
      rw [sheets,trace,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,map_sum]
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    apply trace_smooth hx u.compact u.inside
    · intro a ha
      exact u.supported _ (fun h => ha (by simp [summand,h]))
    intro a
    have ht : ContDiffAt ℝ ∞ (fun z => (branch hx u.inside a z).1) x :=
      ((germ hx u.inside a).analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hg : ContDiffAt ℝ ∞ (fun z => factor R i u.target p (branch hx u.inside a z).2) x :=
      ((factor_branch R hx u.inside a p).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hpt : (branch hx u.inside a x).1 ∈ (P u.target).coordinates.domain := by
      rw [branch_center]
      exact u.inside a.property.1
    have hp := hv.contDiffAt ((P u.target).coordinates.isOpen.mem_nhds hpt)
    apply L.contDiff.contDiffAt.comp x
    simp only [summand,div_eq_mul_inv]
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (u.smooth.contDiffAt.comp x ht)).mul
      (hp.comp x ht)).mul (hg.inv (factor_nonzero R i u.target p _))
  have he : sheets R p u i v = fun z =>
      (Complex.reCLM (sheets R p u i v z) : ℂ) +
        (Complex.imCLM (sheets R p u i v z) : ℂ) * Complex.I :=
    funext fun _ => (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hproj Complex.reCLM)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hproj Complex.imCLM)).mul contDiffAt_const)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
