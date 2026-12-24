import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalParabolicSLFrame

/-! The original parabolic holonomy has a continuous local unit-width
frame. Its signed primitive width remains visible in the projective chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

private def cuspScale (B : SL(2, ℝ)) : ℝ := Real.sqrt |B 0 1|

private theorem cuspScale_ne (B : SL(2, ℝ)) (hB : B 0 1 ≠ 0) : cuspScale B ≠ 0 :=
  (Real.sqrt_pos.2 (abs_pos.mpr hB)).ne'

private def cuspFrameEntries (B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cuspScale B, 0; (B 1 1 - 1) * cuspScale B / B 0 1, (cuspScale B)⁻¹]

private def cuspFrame (B : SL(2, ℝ)) : SL(2, ℝ) :=
  if h : B 0 1 ≠ 0 then
    ⟨cuspFrameEntries B, by
      rw [Matrix.det_fin_two]
      change cuspScale B * (cuspScale B)⁻¹ - 0 * _ = 1
      simp only [zero_mul, sub_zero, mul_inv_cancel₀ (cuspScale_ne B h)]⟩
  else 1

private theorem cuspFrame_conjugates (B : SL(2, ℝ)) (hT : Matrix.trace B.val = 2)
    (hB : B 0 1 ≠ 0) :
    ∃ e : ℝ, |e| = 1 ∧ B = cuspFrame B * unipotent e * (cuspFrame B)⁻¹ := by
  let b := B 0 1
  let v := cuspScale B
  let e := b / |b|
  have hb : b ≠ 0 := hB
  have hv : v ≠ 0 := cuspScale_ne B hB
  have hSq : v ^ 2 = |b| := Real.sq_sqrt (abs_nonneg _)
  have hAbs : |e| = 1 := by simp [e, abs_div, abs_ne_zero.mpr hb]
  have hDet := B.property
  rw [Matrix.det_fin_two] at hDet
  have hTrace : B 0 0 + B 1 1 = 2 := by simpa only [Matrix.trace_fin_two] using hT
  have hF : (cuspFrame B).val = cuspFrameEntries B := by simp only [cuspFrame, dite_eq_left hB]
  have hLower : B 1 0 * b + (B 1 1 - 1) ^ 2 = 0 := by
    have h00 : B 0 0 = 2 - B 1 1 := by linarith only [hTrace]
    rw [h00] at hDet
    dsimp only [b]
    nlinarith only [hDet]
  have hProd : B * cuspFrame B = cuspFrame B * unipotent e := by
    apply Subtype.ext
    change B.val * (cuspFrame B).val = (cuspFrame B).val * (unipotent e).val
    rw [hF]
    have h00 : B 0 0 * v + b * ((B 1 1 - 1) * v / b) = v := by
      field_simp [hb]
      linarith only [hTrace]
    have h01 : b * v⁻¹ = v * e := by
      rw [show e = b / v ^ 2 from by rw [hSq]]
      field_simp [hv]
    have h10 : B 1 0 * v + B 1 1 * ((B 1 1 - 1) * v / b) = (B 1 1 - 1) * v / b := by
      field_simp [hb]
      nlinarith only [hLower]
    have h11 : B 1 1 * v⁻¹ = ((B 1 1 - 1) * v / b) * e + v⁻¹ := by
      rw [show e = b / v ^ 2 from by rw [hSq]]
      field_simp [hv, hb]
      ring
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [cuspFrameEntries, unipotent, Matrix.mul_apply, Fin.sum_univ_two, b, v] using h00
    · simpa [cuspFrameEntries, unipotent, Matrix.mul_apply, Fin.sum_univ_two, b, v] using h01
    · simpa [cuspFrameEntries, unipotent, Matrix.mul_apply, Fin.sum_univ_two, b, v] using h10
    · simpa [cuspFrameEntries, unipotent, Matrix.mul_apply, Fin.sum_univ_two, b, v] using h11
  exact ⟨e, hAbs, calc
    B = (B * cuspFrame B) * (cuspFrame B)⁻¹ := by group
    _ = _ := by rw [hProd]⟩

private theorem cuspFrame_continuousAt {X : Type*} [TopologicalSpace X]
    {B : X → SL(2, ℝ)} {x : X} (hB : ContinuousAt B x) (hTop : B x 0 1 ≠ 0) :
    ContinuousAt (fun s => cuspFrame (B s)) x := by
  have hE (i j : Fin 2) : ContinuousAt (fun s => B s i j) x := by
    have h : Continuous (fun C : SL(2, ℝ) => C i j) := by fun_prop
    exact h.continuousAt.comp' hB
  have hv : ContinuousAt (fun s => cuspScale (B s)) x :=
    Real.continuous_sqrt.continuousAt.comp' (hE 0 1).abs
  have hn : ∀ᶠ s in 𝓝 x, B s 0 1 ≠ 0 := (hE 0 1).tendsto.eventually_ne hTop
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hM : ContinuousAt (fun s => cuspFrameEntries (B s)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hv
    · exact continuousAt_const
    · exact (((hE 1 1).sub continuousAt_const).mul hv).div (hE 0 1) hTop
    · exact hv.inv₀ (cuspScale_ne _ hTop)
  exact hM.congr (hn.mono fun s hs => by
    simp only [Function.comp_apply, cuspFrame, dite_eq_left hs])

/-- Actual parabolic holonomies have continuous unit-width SL frames locally
on their original parabolic locus. The width is genuinely signed. -/
theorem actual_parabolic_unit_frame_continuous_locally {X : Type*} [TopologicalSpace X]
    {A : X → PSL2} {x : X} (hA : ContinuousAt A x) (hPar : ∀ s, IsParabolicPSL (A s)) :
    ∃ C : X → SL(2, ℝ), ContinuousAt C x ∧ ∀ᶠ s in 𝓝 x,
      ∃ e : ℝ, |e| = 1 ∧ A s = q (C s) * q (unipotent e) * (q (C s))⁻¹ := by
  obtain ⟨F, hF, hData⟩ := exists_continuousAt_parabolic_SL_lift (A x) (hPar x)
  let B (s : X) := F (A s)
  have hB : ContinuousAt B x := hF.comp' hA
  have hNear := hA.tendsto.eventually hData
  have hTrace : ∀ᶠ s in 𝓝 x, Matrix.trace (B s).val = 2 := by
    filter_upwards [hNear] with s hs
    have hn := (isParabolicPSL_iff_originalAbsoluteTrace (A s)).mp (hPar s) |>.2
    change q (B s) = A s ∧ 0 < Matrix.trace (B s).val at hs
    rw [← hs.1, show q (B s) = (QuotientGroup.mk (B s) : PSL2) from rfl,
      originalAbsoluteTrace_project, abs_of_pos hs.2] at hn
    exact hn
  obtain ⟨P, t, hP⟩ := normal_form_trace_two (B x) hTrace.self_of_nhds
  have ht : t ≠ 0 := by
    intro ht
    subst t
    have hOne : B x = 1 := by simpa using hP
    have hx := hNear.self_of_nhds.1
    change q (B x) = A x at hx
    rw [hOne, map_one] at hx
    exact ((isParabolicPSL_iff_originalAbsoluteTrace (A x)).mp (hPar x)).1 hx.symm
  let G (s : X) := P⁻¹ * B s * P
  have hG : ContinuousAt G x := (continuousAt_const.mul hB).mul continuousAt_const
  have hGx : G x = unipotent t := by rw [show G x = P⁻¹ * B x * P from rfl, hP]; group
  have hTop : G x 0 1 ≠ 0 := by simpa [hGx, unipotent] using ht
  let C (s : X) := P * cuspFrame (G s)
  refine ⟨C, continuousAt_const.mul (cuspFrame_continuousAt hG hTop), ?_⟩
  have hE : Continuous (fun M : SL(2, ℝ) => M 0 1) := by fun_prop
  have hNZ := (hE.continuousAt.comp' hG).tendsto.eventually_ne hTop
  filter_upwards [hNear, hTrace, hNZ] with s hs hTs hn
  have hTG : Matrix.trace (G s).val = 2 := by
    simpa only [G, inv_inv] using (trace_conjugate (B s) (P⁻¹)).trans hTs
  obtain ⟨e, he, hGE⟩ := cuspFrame_conjugates (G s) hTG hn
  refine ⟨e, he, ?_⟩
  have hBC : B s = C s * unipotent e * (C s)⁻¹ := by
    calc
      B s = P * G s * P⁻¹ := by dsimp only [G]; group
      _ = _ := by rw [hGE]; dsimp only [C]; group
  change q (B s) = A s ∧ _ at hs
  rw [← hs.1, hBC, map_mul, map_mul, map_inv]

end WP.V5.Local.BorderedSource
