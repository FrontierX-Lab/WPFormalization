import Papers.WP.Proof.Local.BallBorel.ParabolicRootEvent
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw
import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! The exact prelimit cusp event on the canonical WP area/angle-rooted
source. The angle drops out by conjugacy, with the original area retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w
namespace WP.V5.Local.SurfaceRooting

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.FN WP.V5.Local.TupleIntegral
open WP.V5.Local.BallBorel WP.V5.Local.CoreEndsDictionary
open WP.V5.Stage1.CyclicUnfold WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem parabolic_conjugate_of_ne_one (q a : PSL2) (ha : a ≠ 1)
    (hp : IsParabolicPSL a) : IsParabolicPSL (q * a * q⁻¹) := by
  obtain ⟨A, hA, hP⟩ := hp
  obtain ⟨Q, rfl⟩ := QuotientGroup.mk_surjective q
  have hn : (QuotientGroup.mk Q : PSL2) * a * (QuotientGroup.mk Q : PSL2)⁻¹ ≠ 1 := by
    intro h
    apply ha
    apply (MulAut.conj (QuotientGroup.mk Q : PSL2)).injective
    simpa only [MulAut.conj_apply, map_one] using h
  apply primitive_trace_two_parabolic hn (Q * A * Q⁻¹)
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA]
  · rw [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
    exact matrix_parabolic_abs_trace A hP

theorem reframe_cusp_event_iff_lift_at (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [IsCancelSMul l.group ℍ] (q : PSL2) (z : ℍ) (hq : q • UpperHalfPlane.I = z) (R : ℝ) :
    (reframedSurface Γ q).val ∈ shortParabolicRootEvent R ↔
      ∃ a : l.group, a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧
        dist z ((a : SL(2, ℝ)) • z) < R := by
  have hDist (a : PSL2) : dist z ((q * a * q⁻¹) • z) =
      dist UpperHalfPlane.I (a • UpperHalfPlane.I) := by
    rw [← hq]
    simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ q).dist_eq]
  constructor
  · rintro ⟨a, ha, hpa, hpos, hsmall⟩
    have ha1 : a ≠ 1 := by
      intro h
      rw [h, one_smul, dist_self] at hpos
      exact lt_irrefl 0 hpos
    let δ : Deck Γ := ⟨q * a * q⁻¹, (mem_reframedSurface Γ q a).mp ha⟩
    let x := l.equivalence.symm δ
    have he : l.equivalence x = δ := l.equivalence.apply_symm_apply δ
    have hf : (QuotientGroup.mk (x : SL(2, ℝ)) : PSL2) = q * a * q⁻¹ :=
      (l.projects x).trans (congrArg Subtype.val he)
    have hx : x ≠ 1 := by
      intro h
      apply ha1
      apply (MulAut.conj q).injective
      change q * a * q⁻¹ = _
      rw [← hf, h]
      simp
    refine ⟨x, hx, (lift_parabolic_iff Γ l x hx).mp ?_, ?_⟩
    · rw [he]
      exact parabolic_conjugate_of_ne_one q a ha1 hpa
    · rw [← hDist a, ← hf, mk_smul] at hsmall
      exact hsmall
  · rintro ⟨x, hx, hTrace, hsmall⟩
    let a : PSL2 := (l.equivalence x : PSL2)
    have ha : a ≠ 1 := by
      intro he
      apply hx
      apply l.equivalence.injective
      rw [map_one]
      exact Subtype.ext he
    let y := q⁻¹ * a * q
    have hy : q * y * q⁻¹ = a := by dsimp only [y]; group
    have hd : dist UpperHalfPlane.I (y • UpperHalfPlane.I) = dist z ((x : SL(2, ℝ)) • z) := by
      rw [← hDist y, hy]
      rw [show a = (QuotientGroup.mk (x : SL(2, ℝ)) : PSL2) from (l.projects x).symm, mk_smul]
    refine ⟨y, (mem_reframedSurface Γ q y).mpr (hy.symm ▸ (l.equivalence x).property),
      ?_, ?_, hd.symm ▸ hsmall⟩
    · have h := parabolic_conjugate_of_ne_one q⁻¹ a ha ((lift_parabolic_iff Γ l x hx).mpr hTrace)
      simpa only [y, inv_inv] using h
    · rw [hd]
      apply dist_pos.mpr
      intro he
      exact hx (IsCancelSMul.eq_one_of_smul (show x • z = z from he.symm))

/-- Exact angularly averaged occupation on the existing finite-area frame law.
The area/angle formula integrates the same full cusp event as native SL. -/
theorem surfaceFrameLaw_cusp_occupation (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (b : ℝ) (hb : 0 < b) (hb2 : b ≤ 2) :
    surfaceFrameLaw Γ {G | G.val ∈ shortParabolicRootEvent (2 * Real.arsinh (b/2))} =
      (area Γ.val univ)⁻¹ * ENNReal.ofReal (b * Nat.card (ParabolicCuspClass l.group)) := by
  let := lift_discrete (Deck Γ.val) l
  let := native_free_of_torsionFree (Deck Γ.val) Γ.val.property.2
  let := lift_free (Deck Γ.val) l
  let μ := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let R := 2 * Real.arsinh (b/2)
  have hArea : area Γ.val univ = μ univ := by
    have h := (liftForward_measurePreserving Γ.val l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ] using h.symm
  obtain ⟨g,P,hClass,hFrame,hOcc⟩ := actual_finite_area_cusp_occupation l.group
    (hArea ▸ Γ.property.2)
  let Ω := ⋃ c, π '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (1/b))
  have hΩ : MeasurableSet Ω := by
    let : Finite (ParabolicCuspClass l.group) := finite_parabolicCuspClass l.group (hArea ▸ Γ.property.2)
    apply MeasurableSet.iUnion
    intro c
    have hY : 1/2 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
    have hS := (Homeomorph.smul (P c) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_horoballStrip 1 (1/b))
    exact hS.image_of_continuousOn_injOn
      (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group).continuousOn
      (actual_wide_cusp_period_injective l.group (P c) (g c).val (g c).property (hFrame c) _ hY)
  have hMass : μ Ω = volume (π ⁻¹' Ω ∩ dirichletDomain Γ.val) := by
    dsimp only [μ]
    rw [WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict l.group
      (dirichletDomain_isFundamental Γ.val l), Measure.map_apply
      (WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection l.group) hΩ,
      Measure.restrict_apply ((WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection l.group) hΩ)]
  have hEvent : {p : ℍ × ℝ | p.1 ∈ dirichletDomain Γ.val ∧
        (reframedSurface Γ.val (modelFrame p)).val ∈ shortParabolicRootEvent R} =
      (π ⁻¹' Ω ∩ dirichletDomain Γ.val) ×ˢ (univ : Set ℝ) := by
    ext p
    have he := reframe_cusp_event_iff_lift_at Γ.val l (modelFrame p) p.1 (modelFrame_smul_I p) R
    have hp : π p.1 ∈ Ω ↔
        ∃ a : l.group, a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧
          dist p.1 ((a : SL(2, ℝ)) • p.1) < R :=
      (actual_cusp_occupation_iff_primitive_short_displacement l.group g P hClass hFrame b hb p.1).trans
        (primitive_short_parabolic_iff_short_parabolic l.group p.1 R)
    simp only [mem_ofPred_eq, mem_prod, mem_inter_iff, mem_preimage, mem_univ,
      he.trans hp.symm, and_comm, true_and]
  let := rotationAngleLaw_isProbability
  let S : Set SurfaceGroup := {G | G.val ∈ shortParabolicRootEvent R}
  have hS : MeasurableSet S := (measurableSet_shortParabolicRootEvent R).preimage measurable_subtype_coe
  change surfaceFrameLaw Γ S = _
  rw [surfaceFrameLaw_apply Γ S hS]
  change (area Γ.val univ)⁻¹ * ((volume : Measure ℍ).prod rotationAngleLaw)
    {p : ℍ × ℝ | p.1 ∈ dirichletDomain Γ.val ∧
      (reframedSurface Γ.val (modelFrame p)).val ∈ shortParabolicRootEvent R} = _
  rw [hEvent, Measure.prod_prod, show rotationAngleLaw univ = 1 from measure_univ, mul_one, ← hMass]
  exact congrArg (fun z => (area Γ.val univ)⁻¹ * z) (hOcc b hb hb2).1

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A} {SB : SourceBundle A hcomplete}

/-- The finite prelimit of (20.5), on the exact source normalized in (20.1). -/
theorem surfaceRootedWPLaw_cusp_occupation (W0 : ClassicalWPSource SB)
    (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (b : ℝ) (hb : 0 < b) (hb2 : b ≤ 2) :
    (surfaceRootedWPLaw SB g n hs
      {Γ | Γ.val ∈ shortParabolicRootEvent (2 * Real.arsinh (b/2))}).toReal =
      b * n / (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) := by
  let R := 2 * Real.arsinh (b/2)
  let S : Set SurfaceGroup := {Γ | Γ.val ∈ shortParabolicRootEvent R}
  let V := 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))
  have hS : MeasurableSet S := (measurableSet_shortParabolicRootEvent R).preimage measurable_subtype_coe
  have hPoint (X : G.Moduli g n (fun _ => 0)) :
      surfaceFrameLaw (SB.cofiniteGroup g n hs X) S =
        (ENNReal.ofReal V)⁻¹ * ENNReal.ofReal (b * n) := by
    let l := chosenSourceLift (A.model g n X).surface
    let := source_lift_discrete (A.model g n X).surface l
    let := source_lift_free (A.model g n X).surface l
    have h := surfaceFrameLaw_cusp_occupation (SB.cofiniteGroup g n hs X) l b hb hb2
    change surfaceFrameLaw (SB.cofiniteGroup g n hs X) S =
        (area (SB.group g n hs X) univ)⁻¹ * ENNReal.ofReal (b * Nat.card (ParabolicCuspClass l.group)) at h
    rw [SB.actualArea, cusp_count_eq (SB.group g n hs X) l ((W0.typeData g n hs).sourceCusps X).peripheral] at h
    exact h
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  change (surfaceRootedWPLaw SB g n hs S).toReal = _
  rw [surfaceRootedWPLaw, Measure.bind_apply hS (measurable_sourceSurfaceLaw SB g n hs).aemeasurable]
  simp only [hPoint, lintegral_const, measure_univ, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hsR : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
  have hpV : 0 < V := mul_pos (by positivity) (by linarith)
  rw [ENNReal.toReal_ofReal hpV.le, ENNReal.toReal_ofReal (by positivity)]
  have hV : V = 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2) := by dsimp only [V]; ring
  rw [hV, div_eq_mul_inv, mul_comm]

end WP.V5.Local.SurfaceRooting
