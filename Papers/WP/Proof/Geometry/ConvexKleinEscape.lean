import Papers.WP.Proof.Geometry.ExtendedKleinBoundary
import Papers.WP.Proof.Geometry.PoincareNearBoundary
import Mathlib.Analysis.Convex.Topology

noncomputable section
open scoped UpperHalfPlane
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicDirichlet

/-- An outside point of a convex set having a true interior disk point
forces a finite real ideal-boundary point into its interior. -/
theorem convex_escape_real_boundary (S : Set ℂ) (hS : Convex ℝ S)
    (c : ℂ) (hc : c ∈ interior S) (hcn : ‖c‖ < 1)
    (w : ℂ) (hw : w ∈ S) (hwn : 1 < ‖w‖) :
    ∃ x : ℝ, extendedKlein (x : ℂ) ∈ interior S := by
  let f : ℝ → ℂ := fun t => (1 - t) • c + t • w
  have hf : Continuous (fun t : ℝ => ‖f t‖) := by dsimp only [f]; fun_prop
  have h₀ : ‖f 0‖ < 1 := by simpa only [f, sub_zero, one_smul, zero_smul, add_zero] using hcn
  have h₁ : 1 < ‖f 1‖ := by simpa only [f, sub_self, zero_smul, one_smul, zero_add] using hwn
  obtain ⟨t, ht, htn⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn ⟨h₀.le, h₁.le⟩
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by intro he; subst t; linarith)
  have htS : f t ∈ interior S := hS.combo_interior_self_mem_interior hc hw
    (sub_pos.mpr ht1) ht.1 (by ring)
  exact exists_real_boundary_in_open (interior S) isOpen_interior (f t) htS htn

/-- Continuity of the actual extended Klein formula transports an open
ideal-boundary neighbourhood to a genuine Euclidean rectangle near the real
axis in the original upper half-plane, with its original area. -/
theorem boundary_interior_gives_rectangle (S : Set ℂ) (x : ℝ)
    (hx : extendedKlein (x : ℂ) ∈ interior S) :
    ∃ a L h : ℝ, 0 < L ∧ 0 < h ∧
      ∀ z ∈ nearBoundaryRectangle a L h, extendedKlein (z : ℂ) ∈ S := by
  have hV : IsOpen (extendedKlein ⁻¹' interior S) :=
    isOpen_interior.preimage continuous_extendedKlein
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (x : ℂ) hx
  refine ⟨x - r / 4, r / 2, r / 4, by positivity, by positivity, ?_⟩
  intro z hz
  have hxr : |z.re - x| ≤ r / 4 := by
    rw [abs_le]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hxsq : (z.re - x) ^ 2 ≤ (r / 4) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ r / 4)).mpr hxr
    simpa only [sq_abs] using h
  have hysq : z.im ^ 2 < (r / 4) ^ 2 := (sq_lt_sq₀ z.im_pos.le (by positivity)).mpr hz.2
  have hd : dist (z : ℂ) (x : ℂ) < r := by
    apply (sq_lt_sq₀ dist_nonneg hr.le).mp
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_zero]
    nlinarith [sq_pos_of_pos hr]
  exact interior_subset (hball hd)

/-- Finite original Poincare area rules out all outside-disk points of the
whole convex set. This conclusion is about S itself, not only its disk cut. -/
theorem convex_finite_poincare_preimage_subset_closedBall (S : Set ℂ) (hS : Convex ℝ S)
    (c : ℂ) (hc : c ∈ interior S) (hcn : ‖c‖ < 1)
    (A : Set ℍ) (hA : volume A ≠ ⊤)
    (hpre : ∀ z : ℍ, extendedKlein (z : ℂ) ∈ S → z ∈ A) :
    S ⊆ closedBall (0 : ℂ) 1 := by
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  by_contra hn
  obtain ⟨x, hx⟩ := convex_escape_real_boundary S hS c hc hcn w hw (lt_of_not_ge hn)
  obtain ⟨a, L, h, hL, hh, hrect⟩ := boundary_interior_gives_rectangle S x hx
  have hsub : nearBoundaryRectangle a L h ⊆ A := fun z hz => hpre z (hrect z hz)
  have hm := measure_mono (μ := volume) hsub
  rw [volume_nearBoundaryRectangle a L h hL hh] at hm
  exact hA (top_le_iff.mp hm)

end WP.Geometry.HyperbolicDirichlet
