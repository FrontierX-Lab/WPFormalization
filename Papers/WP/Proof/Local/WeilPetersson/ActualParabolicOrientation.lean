import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalParabolicUnitFrame

/-! Positive primitive translation is a conjugacy-invariant, locally constant
orientation of the actual projective parabolic locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped MatrixGroups

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign projective_class_neg_eq)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

/-- The oriented primitive cusp translates by one in a real determinant-one frame. -/
def PositiveParabolicPSL (a : PSL2) : Prop :=
  IsConj (q (unipotent 1)) a

theorem positiveParabolicPSL_iff_of_conj {a b : PSL2} (h : IsConj a b) :
    PositiveParabolicPSL a ↔ PositiveParabolicPSL b :=
  ⟨fun ha => ha.trans h, fun hb => hb.trans h.symm⟩

/-- The projective oriented class supplies a true unit-width frame for
any coherent SL lift, keeping both possible SL signs. -/
theorem positiveParabolicPSL_unit_frame (a : SL(2, ℝ)) (h : PositiveParabolicPSL (q a)) :
    ∃ P : SL(2, ℝ), inFrame P a = unipotent 1 ∨ inFrame P a = -unipotent 1 := by
  obtain ⟨d, hd⟩ := isConj_iff.mp h
  obtain ⟨P, hP⟩ := QuotientGroup.mk_surjective d
  change q P = d at hP
  refine ⟨P, sl_mk_eq_sign _ _ ?_⟩
  change q (P⁻¹ * a * P) = q (unipotent 1)
  simp only [map_mul, map_inv, hP]
  rw [← hd]
  simp [mul_assoc]

/-- The exact normalized SL frame identifies its own positive PSL orientation. -/
theorem positiveParabolicPSL_of_unit_frame (P a : SL(2, ℝ))
    (h : inFrame P a = unipotent 1 ∨ inFrame P a = -unipotent 1) :
    PositiveParabolicPSL (q a) := by
  have hQ : q (inFrame P a) = q (unipotent 1) := by
    rcases h with h | h
    · rw [h]
    · rw [h]
      exact projective_class_neg_eq _
  apply isConj_iff.mpr
  refine ⟨q P,?_⟩
  rw [← hQ]
  simp only [inFrame,map_mul,map_inv]
  simp [mul_assoc]

private theorem unipotent_neg_unit_projective_ne (e : ℝ) (he : e ≠ 0) :
    q (unipotent e) ≠ q (unipotent (-e)) := by
  intro h
  rcases sl_mk_eq_sign _ _ h.symm with hA | hA
  · have hEntry := congrArg (fun (a : SL(2, ℝ)) => a 0 1) hA
    change -e = e at hEntry
    exact he (by linarith)
  · have hEntry := congrArg (fun (a : SL(2, ℝ)) => a 0 0) hA
    norm_num [unipotent] at hEntry

private theorem abs_unit_eq_or_neg {e f : ℝ} (he : |e| = 1) (hf : |f| = 1) :
    f = e ∨ f = -e := by
  have hs : |f| = |e| := hf.trans he.symm
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp (by rw [← sq_abs f, ← sq_abs e, hs])

/-- Along any continuous family of actual parabolics, nearby holonomies
belong to the same oriented parabolic conjugacy class. -/
theorem eventually_isConj_actual_parabolic {X : Type*} [TopologicalSpace X]
    {A : X → PSL2} {x : X} (hA : ContinuousAt A x) (hPar : ∀ y, IsParabolicPSL (A y)) :
    ∀ᶠ y in 𝓝 x, IsConj (A x) (A y) := by
  obtain ⟨C, hC, hNear⟩ := actual_parabolic_unit_frame_continuous_locally hA hPar
  obtain ⟨e, he, hX⟩ := hNear.self_of_nhds
  let B (y : X) := (q (C y))⁻¹ * A y * q (C y)
  have hB : ContinuousAt B x := by
    have hQ : ContinuousAt (fun y => q (C y)) x := QuotientGroup.continuous_mk.continuousAt.comp' hC
    exact (hQ.inv.mul hA).mul hQ
  have hBX : B x = q (unipotent e) := by
    change (q (C x))⁻¹ * A x * q (C x) = _
    rw [hX]
    simp [mul_assoc]
  have he₀ : e ≠ 0 := by
    intro h
    simp [h] at he
  have hOther : B x ≠ q (unipotent (-e)) := hBX ▸ unipotent_neg_unit_projective_ne e he₀
  filter_upwards [hNear, hB.tendsto.eventually_ne hOther] with y hy hY
  obtain ⟨f, hf, hYeq⟩ := hy
  have hBY : B y = q (unipotent f) := by
    change (q (C y))⁻¹ * A y * q (C y) = _
    rw [hYeq]
    simp [mul_assoc]
  have hfEq : f = e := (abs_unit_eq_or_neg he hf).resolve_right
    (fun h => hY (by rw [hBY, h]))
  subst f
  exact (isConj_iff.mpr ⟨q (C x), hX.symm⟩).symm.trans
    (isConj_iff.mpr ⟨q (C y), hYeq.symm⟩)

end WP.V5.Local.WPSource
