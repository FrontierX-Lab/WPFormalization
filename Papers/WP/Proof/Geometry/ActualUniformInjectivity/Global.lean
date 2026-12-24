import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Radius
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.CuspRadius
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ProjectionArea.CollarRadius

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ShortCollarSelection WP.V5.Geometry.ConformalNormal
open Set Metric Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- ONE positive computed GLOBAL injectivity radius before ALL original
source groups, genera, cusp catalogues and points, on the SAME sole filled
carrier/omega/actualWeight. Every geometric regional bound and the actual
whole-point cover are supplied in the proof; no caller geometry, volume,
curvature, local-radius or injectivity conclusion is an input. -/
theorem actual_uniform_global_injectivity : ∃eps : ℝ, 0<eps ∧
    ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ENNReal.ofReal eps < globalInjectivityRadius (actualWeight C) := by
  classical
  let d := min collarDelta protectedCuspDepth
  have hd : 0<d := lt_min collarDelta_positive protectedCuspDepth_positive
  obtain ⟨ec,hc,hcusp⟩ := actual_whole_cusp_uniform_injectivity protectedCuspDepth
    protectedCuspDepth_positive protectedCuspDepth_lt_fill
  obtain ⟨el,hl,hcollar⟩ := actual_whole_collar_uniform_injectivity
  obtain ⟨et,ht,hthick⟩ := actual_thick_uniform_injectivity d hd
  let E := min ec (min el et)
  have hE : 0<E := lt_min hc (lt_min hl ht)
  have hEC : E≤ec := min_le_left _ _
  have hEL : E≤el := (min_le_right _ _).trans (min_le_left _ _)
  have hET : E≤et := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨E/2,half_pos hE,?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  have hpoint : ∀p : FilledPoint C.lift.group, ENNReal.ofReal E ≤ injectivityRadius (actualWeight C) p := by
    intro p
    cases p with
    | inr c =>
      exact (ENNReal.ofReal_le_ofReal hEC).trans
        (hcusp Gamma n C c (newPoint C.lift.group c) (Or.inr rfl)).le
    | inl q =>
      by_cases hTail : ∃j : Fin C.atlas.count, q∈range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive)
      · obtain ⟨j,hj⟩ := hTail
        have hreg : q∈cuspClassRegionAt C.lift.group protectedCuspDepth (sourceCuspEquiv C j) := by
          rw [sourceCuspEquiv_region]
          rwa [uniform_tail_range] at hj
        exact (ENNReal.ofReal_le_ofReal hEC).trans
          (hcusp Gamma n C (sourceCuspEquiv C j) (oldPoint C.lift.group q)
            (Or.inl ⟨q,subset_closure hreg,rfl⟩)).le
      · by_cases hCol : ∃c : Classes.Primitive C.lift.group,
          Classes.length C.lift.group c≤collarDelta ∧ q∈fourBuffer C.lift.group c
        · obtain ⟨c,hc,hq⟩ := hCol
          exact (ENNReal.ofReal_le_ofReal hEL).trans (hcollar Gamma n C c hc q hq).le
        · obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective C.lift.group q
          have hN : ∀j : Fin C.atlas.count, OrbitSurface.projection C.lift.group x∉
              range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive) :=
            fun j hj => hTail ⟨j,hj⟩
          have hL : ∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
              OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c :=
            fun c hc hq => hCol ⟨c,hc,hq⟩
          have hmove : ∀gamma : C.lift.group, gamma≠1 → d≤dist x ((gamma:SL(2,ℝ)) • x) := by
            rcases actual_three_region_cover C protectedCuspDepth protectedCuspDepth_positive x with hcol|htail|hbig
            · exact False.elim (hCol hcol)
            · exact False.elim (hTail htail)
            · exact hbig
          exact (ENNReal.ofReal_le_ofReal hET).trans (hthick Gamma n C x hN hL hmove).le
  have hglobal : ENNReal.ofReal E≤globalInjectivityRadius (actualWeight C) := le_iInf hpoint
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hE).mpr (by linarith)) hglobal
end WP.V5.Spectral.UniformInjectivity
