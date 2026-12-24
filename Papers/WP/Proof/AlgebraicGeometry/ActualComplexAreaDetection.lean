import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaLinear
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaIsolation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaCurvature

/-! A form detecting a prescribed nonzero complex direction at an arbitrary
marked chart point, including points with nontrivial stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
namespace Area

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

variable (R : P.Pairs) {i : Index Y} {z : RealModel d}

theorem centre (hz : complexify d z ∈ (P i).coordinates.domain)
    (u : Cutoff P) (a : Branches R i u (complexify d z)) (h : a.val.1 = complexify d z) :
    sheetMove R i u hz a z = z := by
  change (complexify d).symm ((branchArrow R i u hz a).branch.change (complexify d z)) = z
  have he : (branchArrow R i u hz a).branch.change (complexify d z) = a.val.1 :=
    (branchArrow R i u hz a).branch.maps_center
  rw [he, h, ContinuousLinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
-- Keep branch indices fixed when changing only the weight on the same support.
theorem detect_real (hz : complexify d z ∈ (P i).coordinates.domain)
    {v : RealModel d} (hv : v ≠ 0) :
    ∃ β : (realDiagram R).forms 2, β.val i z ![v, rotate d v] ≠ 0 := by
  obtain ⟨u, hu, ⟨b⟩, hb⟩ := isolate R hz
  let A := Branches R i u (complexify d z)
  let _ : Finite A := fibre_finite R hz u.compact u.inside
  let _ := Fintype.ofFinite A
  let m (a : A) := sheetMove R i u hz a
  have hm (a : A) : m a z = z := centre R hz u a (hb a)
  have hs : z ∈ (m b).source := (good_near R i u hz).self_of_nhds.1 b
  have hv' : fderiv ℝ (m b) z v ≠ 0 := by
    apply derivative_ne_zero (branchArrow R i u hz b) _ hv
    rwa [← Arrow.homeo_source]
  obtain ⟨L, hL⟩ := coordinate hv'
  let q := square u z L
  let f (a : A) := linear u z L ∘ m a
  have hsum : realMass R i q =ᶠ[𝓝 z] fun y => ∑ a : A, f a y * f a y := by
    filter_upwards [good_near R i q hz] with y hy
    refine hy.2.2.2.trans ?_
    change (∑ᶠ a : A, q.realWeight (m a y)) = _
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ => square_apply u z L (m a y)
  have ha : ∀ᶠ y in 𝓝 z, ∀ a : A, ContDiffAt ℝ ∞ (f a) y := by
    filter_upwards [good_near R i u hz] with y hy a
    let c := branchArrow R i u hz a
    have hy' : y ∈ (realDiagram R).overlap c := by
      rw [← c.homeo_source]
      exact hy.1 a
    exact (linear_smooth u z L).contDiffAt.comp y
      (((realDiagram R).smooth c).contDiffAt (((realDiagram R).overlapOpen c).mem_nhds hy'))
  have hf (a : A) : f a z = 0 := by
    change linear u z L (m a z) = 0
    rw [hm a, linear_zero]
  have hd : HasFDerivAt (linear u z L) L (m b z) := by
    rw [hm b]
    exact linear_derivative u z L hu
  have hm' : HasFDerivAt (m b) (fderiv ℝ (m b) z) z :=
    (branchArrow R i u hz b).derivative hs
  have he : fderiv ℝ (f b) z v ≠ 0 := by
    rw [show f b = linear u z L ∘ m b from rfl, (hd.comp z hm').fderiv]
    exact hL
  refine ⟨(realDiagram R).differential 1 (potential R q), ?_⟩
  rw [curvature R q (i := i) (x := z) hz]
  exact detects f (rotate d) rotate_twice (smooth R q hz) hsum ha hf ⟨b, he⟩

end Area

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

theorem detecting_form (R : P.Pairs) {i : Index Y} {x : Model d}
    (hx : x ∈ (P i).coordinates.domain) {v : Model d} (hv : v ≠ 0) :
    ∃ β : (realDiagram R).forms 2, β.val i ((complexify d).symm x)
      ![(complexify d).symm v, (complexify d).symm (Complex.I • v)] ≠ 0 := by
  have hz : complexify d ((complexify d).symm x) ∈ (P i).coordinates.domain := by
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hw : (complexify d).symm v ≠ 0 := fun h =>
    hv ((complexify d).symm.injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ⟩ := Area.detect_real R hz hw
  rw [Area.rotate_apply, ContinuousLinearEquiv.apply_symm_apply] at hβ
  exact ⟨β, hβ⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
