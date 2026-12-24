import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAxisFoldPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCChamberArcs

/-! Clip a genuine finite semicircle between consecutive fold contacts,
and retain its simple path inside the original finite chamber. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.FN

private theorem bc_semicircle_height_eq {u v : ℝ} {z w : ℍ}
    (hz : z ∈ bcSemicircle u v) (hw : w ∈ bcSemicircle u v) (h : z.re = w.re) : z = w := by
  apply UpperHalfPlane.ext_re_im h
  change (z.re-u)*(z.re-v)+z.im^2 = 0 at hz
  change (w.re-u)*(w.re-v)+w.im^2 = 0 at hw
  rw [h] at hz
  have hE : (z.im-w.im)*(z.im+w.im) = 0 := by linear_combination hz - hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right (add_pos z.im_pos w.im_pos).ne')

private theorem bc_straight_parameter_mem (z w : ℝ) (hzw : z ≤ w) (s : unitInterval) :
    z + (w-z)*(s:ℝ) ∈ Icc z w := by
  refine ⟨?_,?_⟩
  · have h := mul_nonneg (sub_nonneg.mpr hzw) s.2.1
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr s.2.2)
    nlinarith only [h]

/-- An embedded path along the physical semicircle, using the ordinary
real coordinate to traverse the segment between its actual endpoints. -/
theorem bc_semicircle_embedded_arc {u v : ℝ} (huv : u < v) {z w : ℍ}
    (hz : z ∈ bcSemicircle u v) (hw : w ∈ bcSemicircle u v) (hzw : z.re < w.re) :
    ∃ F : Path z w, Function.Injective F ∧ range F ⊆ bcSemicircle u v ∧
      (∀ s : unitInterval, (F s).re = z.re + (w.re-z.re)*(s:ℝ)) := by
  let r (s : unitInterval) := z.re + (w.re-z.re)*(s:ℝ)
  have hr (s : unitInterval) : r s ∈ Icc z.re w.re :=
    bc_straight_parameter_mem z.re w.re hzw.le s
  have h₀ := (bc_semicircle_real_extent huv hz).1
  have h₁ := (bc_semicircle_real_extent huv hw).2
  have hP (s : unitInterval) : 0 < (r s-u)*(v-r s) :=
    mul_pos (sub_pos.mpr (h₀.trans_le (hr s).1)) (sub_pos.mpr ((hr s).2.trans_lt h₁))
  let m (s : unitInterval) : ℂ := ⟨r s, Real.sqrt ((r s-u)*(v-r s))⟩
  have hM : Continuous m := by
    have h : Continuous (fun s : unitInterval =>
        (r s : ℂ) + (Real.sqrt ((r s-u)*(v-r s)) : ℂ) * Complex.I) := by
      unfold r
      fun_prop
    convert h using 1
    funext s
    apply Complex.ext <;> simp [m]
  have hMP (s : unitInterval) : 0 < (m s).im := Real.sqrt_pos.2 (hP s)
  let f (s : unitInterval) : ℍ := ⟨m s,hMP s⟩
  have hc (s : unitInterval) : f s ∈ bcSemicircle u v := by
    change (r s-u)*(r s-v)+Real.sqrt ((r s-u)*(v-r s))^2 = 0
    rw [Real.sq_sqrt (hP s).le]
    ring
  have hZ : f 0 = z := bc_semicircle_height_eq (hc 0) hz (by
    change r 0 = z.re
    simp [r])
  have hW : f 1 = w := bc_semicircle_height_eq (hc 1) hw (by
    change r 1 = w.re
    simp [r])
  let F : Path z w := ⟨⟨f,hM.upperHalfPlaneMk hMP⟩,hZ,hW⟩
  refine ⟨F,?_,?_,fun _ => rfl⟩
  · intro s s' h
    have hRe := congrArg UpperHalfPlane.re h
    change r s = r s' at hRe
    have h0 : (w.re-z.re)*((s:ℝ)-s') = 0 := by
      dsimp [r] at hRe
      linarith
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_pos.mpr hzw).ne'))
  · rintro _ ⟨s,rfl⟩
    exact hc s

/-- A path in a developing chart with two literal fold endpoints and
ordinary interior points stays in the closed original chamber. -/
theorem actual_bc_finite_clip_path_to_chamber (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) {z w : ℍ} (F : Path z w)
    (hZ : R.geometry.atlas.chart v • z ∈ bcFiniteDevelopedClosedTiles t R)
    (hW : R.geometry.atlas.chart v • w ∈ bcFiniteDevelopedClosedTiles t R)
    (hInt : ∃ s ∈ Ioo (0 : unitInterval) 1,
      R.geometry.atlas.chart v • F s ∈ interior (bcFiniteDevelopedClosedTiles t R))
    (hAvoid : ∀ s ∈ Ioo (0 : unitInterval) 1,
      R.geometry.atlas.chart v • F s ∉ bcFiniteDevelopedFolds t R) :
    ∀ s : unitInterval, R.geometry.atlas.chart v • F s ∈ bcFiniteDevelopedClosedTiles t R := by
  let g (s : unitInterval) := R.geometry.atlas.chart v • F s
  have hCont : Continuous g := (continuous_const_smul _).comp F.continuous
  let S := g '' Ioo (0 : unitInterval) 1
  have hPre : IsPreconnected S := isPreconnected_Ioo.image g hCont.continuousOn
  obtain ⟨s₀,hs₀,hsInt⟩ := hInt
  have hNonempty : (S ∩ interior (bcFiniteDevelopedClosedTiles t R)).Nonempty :=
    ⟨g s₀,⟨s₀,hs₀,rfl⟩,hsInt⟩
  have hNo : Disjoint S (bcFiniteDevelopedFolds t R) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩
    exact hAvoid s hs
  have hClip := actual_bc_finite_connected_arc_in_chamber t R hPre hNonempty hNo
  intro s
  by_cases h₀ : s = 0
  · rwa [h₀,F.source]
  by_cases h₁ : s = 1
  · rwa [h₁,F.target]
  exact interior_subset (hClip ⟨s,⟨lt_of_le_of_ne s.2.1 (Ne.symm h₀),
    lt_of_le_of_ne s.2.2 h₁⟩,rfl⟩)

end WP.V5.Brownian.BC.FiniteForestGeometry
