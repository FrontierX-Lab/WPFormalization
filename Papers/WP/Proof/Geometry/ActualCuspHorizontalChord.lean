import Papers.WP.Proof.Geometry.ActualCuspTangencyNormal
import Mathlib.Topology.Order.IntermediateValue

/-! The actual geodesic chord between two width-one cusp coordinates
stays in the cap and is bounded by the physical horocycle arc length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open WP.Geometry.HyperbolicGaussBonnet
open HyperbolicModel.Axial.AxisClassification

/-- Complementary horocycle arcs may be replaced by genuine hyperbolic
geodesic chords with the same endpoints and no extra physical length. -/
theorem exists_actual_horizontal_cusp_chord
    (x y h : ℝ) (hxy : x < y) (hh : 0 < h) :
    ∃ (a : ℝ → ℍ) (ell : ℝ), Isometry a ∧ 0 < ell ∧ ell ≤ (y-x)/h ∧
      a 0 = cuspNormalPoint x h hh ∧ a ell = cuspNormalPoint y h hh ∧
      StrictMono (fun t => (a t).re) ∧ ∀ t ∈ Icc 0 ell, h ≤ (a t).im := by
  let m := (x+y)/2
  let R := Real.sqrt ((x-m)^2+h^2)
  have hRad : 0 < (x-m)^2+h^2 := by positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hRad
  have hR₂ : R^2 = (x-m)^2+h^2 := Real.sq_sqrt (le_of_lt hRad)
  let C : Set ℍ := {z | (z.re-m)^2+z.im^2 = R^2}
  obtain ⟨β,hβ,hβC⟩ := semicircle_isometric_line m R hR
  have hβreal : Function.Injective (fun t => (β t).re) := by
    intro s t he
    have hs := hβC ▸ mem_range_self (f := β) s
    have ht := hβC ▸ mem_range_self (f := β) t
    change ((β s).re-m)^2+(β s).im^2 = R^2 at hs
    change ((β t).re-m)^2+(β t).im^2 = R^2 at ht
    change (β s).re = (β t).re at he
    rw [he] at hs
    have him : (β s).im = (β t).im := by
      have hSquare : (β s).im^2 = (β t).im^2 := by linarith only [hs,ht]
      exact (sq_eq_sq₀ (β s).im_pos.le (β t).im_pos.le).mp hSquare
    exact hβ.injective (UpperHalfPlane.ext_re_im he him)
  obtain ⟨γ,hγ,hγC,hMono⟩ : ∃ γ : ℝ → ℍ, Isometry γ ∧ range γ = C ∧
      StrictMono (fun t => (γ t).re) := by
    rcases (UpperHalfPlane.continuous_re.comp hβ.continuous).strictMono_of_inj hβreal with hM | hM
    · exact ⟨β,hβ,hβC,hM⟩
    · let γ (t : ℝ) := β (-t)
      have hI : Isometry γ := hβ.comp (isometry_neg : Isometry (Neg.neg : ℝ → ℝ))
      have hR' : range γ = C := by
        change range (β ∘ Neg.neg) = _
        rw [Function.Surjective.range_comp neg_surjective,hβC]
      exact ⟨γ,hI,hR',fun s t hst => hM (neg_lt_neg hst)⟩
  let q := cuspNormalPoint x h hh
  let w := cuspNormalPoint y h hh
  have hq : q ∈ C := by
    change (x-m)^2+h^2 = R^2
    exact hR₂.symm
  have hw : w ∈ C := by
    change (y-m)^2+h^2 = R^2
    rw [hR₂]
    dsimp only [m]
    ring
  obtain ⟨s,hs⟩ := hγC.symm ▸ hq
  obtain ⟨t,ht⟩ := hγC.symm ▸ hw
  have hst : s < t := hMono.lt_iff_lt.mp (by
    rw [hs,ht]
    exact hxy)
  let ell := t-s
  let a (u : ℝ) := γ (s+u)
  have ha : Isometry a := hγ.comp (isometry_add_left s)
  have ha₀ : a 0 = q := by simpa [a] using hs
  have ha₁ : a ell = w := by simpa [a,ell,add_sub_cancel_left] using ht
  have hMono' : StrictMono (fun u => (a u).re) := fun u v huv =>
    hMono (add_lt_add_right huv s)
  have hD : dist q w = ell := by
    rw [← hs,← ht,hγ.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hst)]
    ring
  have hShift : unipotent (y-x) • q = w := by
    rw [unipotent_smul,UpperHalfPlane.ext_iff,UpperHalfPlane.coe_vadd]
    apply Complex.ext <;> simp [q,w,cuspNormalPoint]
  have hLen := unipotent_displacement_le (y-x) q
  rw [hShift,hD,abs_of_pos (sub_pos.mpr hxy)] at hLen
  refine ⟨a,ell,ha,sub_pos.mpr hst,hLen,ha₀,ha₁,hMono',fun u hu => ?_⟩
  have hx : x ≤ (a u).re := by
    have h := hMono'.monotone hu.1
    simpa [ha₀,q,cuspNormalPoint] using h
  have hy : (a u).re ≤ y := by
    have h := hMono'.monotone hu.2
    simpa [ha₁,w,cuspNormalPoint] using h
  have hSome : a u ∈ C := hγC ▸ mem_range_self (f := γ) (s+u)
  change ((a u).re-m)^2+(a u).im^2 = R^2 at hSome
  rw [hR₂] at hSome
  have hProd := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hSq : h^2 ≤ (a u).im^2 := by
    dsimp only [m] at hSome
    nlinarith only [hSome,hProd]
  exact (sq_le_sq₀ hh.le (a u).im_pos.le).mp hSq

end WP.Geometry.HyperbolicCusps
