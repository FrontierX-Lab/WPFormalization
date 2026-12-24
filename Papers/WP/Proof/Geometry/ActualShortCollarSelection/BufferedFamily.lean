import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Catalogue
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.SourceFiniteArea
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Displacement
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.ThinSeparation
import Papers.WP.Proof.Geometry.ActualUniformCusps.Tails

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ShortCollarSelection
open Set Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops WP.Geometry.HyperbolicCollar
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.UniformCusps WP.V5.Local.WPSource
open scoped UpperHalfPlane MatrixGroups
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Actual quotient image of the FULL closed six-b physical buffer, with
all angular points retained. The frame is computed from the original class. -/
def classBufferedRegion (c:Classes.Primitive Γ):Set (OrbitSurface Γ):=
  actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
    (translationLength (classDeck Γ c)) ''
      {p:ℝ×ℝ|oldFermiDensity (translationLength (classDeck Γ c)) p.1 ≤ 6*collarB}

omit [DiscreteTopology Γ] in
lemma class_buffer_subset_small (c:Classes.Primitive Γ) (hc:Classes.length Γ c≤collarDelta):
    classBufferedRegion Γ c ⊆ OrbitSurface.projection Γ ''
      {z:ℍ|dist z ((classDeck Γ c:SL(2,ℝ)) • z)<1/2}:=by
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,?_,rfl⟩
  exact hyperbolic_buffer_small_displacement _ (classDeck_hyperbolic Γ c) p.1
    (translationLength (classDeck Γ c)*p.2)
    (by rw [classDeck_length Γ c];exact hc.trans collarDelta_lt_half.le) hp

lemma class_buffer_subset_standard_collar (c:Classes.Primitive Γ)
    (hc:Classes.length Γ c≤collarDelta):
    classBufferedRegion Γ c ⊆ classCollar Γ c:=by
  rintro _ ⟨p,hp,rfl⟩
  have hr:=buffer_inside_standard_width _ p.1
    (translationLength_pos _ (classDeck_hyperbolic Γ c))
    (by rw [classDeck_length Γ c];exact hc.trans collarDelta_lt_half.le) hp
  have htrace:Classes.trace Γ c=OrbitSurface.projection Γ ''
      range (hyperbolicAxis (classDeck Γ c) (classDeck_hyperbolic Γ c)):=
    representedAxis_projected_trace_eq Γ (Classes.representative Γ c) (classDeck Γ c)
      (classDeck_hyperbolic Γ c) ((deckEquiv Γ).apply_symm_apply _).symm
  change Metric.infDist _ (Classes.trace Γ c)<_
  rw [htrace,←classDeck_length Γ c]
  change actualFermiMap Γ _ _ p∈{q|Metric.infDist q _<_}
  rw [←projection_image_metric_tube Γ _ (range_nonempty _) _]
  refine ⟨_,?_,rfl⟩
  change Metric.infDist _ _<_
  rw [conjugated_fermi_axis_distance]
  exact abs_lt.mpr hr

/-- All DISTINCT original short classes have disjoint full six-b
buffers. This consumes actual simplicity/disjointness produced internally. -/
theorem all_short_buffers_pairwise_disjoint (hfinite:OrbitSurface.area Γ univ≠⊤)
    (c d:Classes.Primitive Γ) (hc:c∈allShortClasses Γ hfinite)
    (hd:d∈allShortClasses Γ hfinite) (hne:c≠d):
    Disjoint (classBufferedRegion Γ c) (classBufferedRegion Γ d):=by
  have hc':Classes.length Γ c<2*WP.External.HyperbolicPacking.epsilon:=by
    have h:=((mem_allShortClasses Γ hfinite c).mp hc).trans_lt collarDelta_lt_half
    simpa only [WP.External.HyperbolicPacking.epsilon,show (2:ℝ)*(1/4)=1/2 by norm_num] using h
  have hd':Classes.length Γ d<2*WP.External.HyperbolicPacking.epsilon:=by
    have h:=((mem_allShortClasses Γ hfinite d).mp hd).trans_lt collarDelta_lt_half
    simpa only [WP.External.HyperbolicPacking.epsilon,show (2:ℝ)*(1/4)=1/2 by norm_num] using h
  exact (classCollars_disjoint_of_short Γ c d hc' hd' hne).mono
    (class_buffer_subset_standard_collar Γ c ((mem_allShortClasses Γ hfinite c).mp hc))
    (class_buffer_subset_standard_collar Γ d ((mem_allShortClasses Γ hfinite d).mp hd))

/-- Actual half-open physical coordinates are injective on the whole
buffer of each original short class, with original period one. -/
theorem short_buffer_coordinates_injective
    (c:Classes.Primitive Γ) (hc:Classes.length Γ c≤collarDelta):
    InjOn (actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)))
      ({r:ℝ|oldFermiDensity (translationLength (classDeck Γ c)) r ≤ 6*collarB} ×ˢ Ico (0:ℝ) 1):=by
  have hinj:=actual_simple_collar_map_injective Γ
    (primitiveLoop Γ (Classes.representative Γ c))
    (WP.Geometry.HyperbolicThin.raw_short_primitiveLoop_simple Γ
      (Classes.representative Γ c) (hc.trans_lt collarDelta_lt_half))
    (primitiveLift Γ (Classes.representative Γ c)) (fun _=>rfl) (classDeck Γ c)
    (primitiveLift_endpoints Γ (Classes.representative Γ c)) (classDeck_hyperbolic Γ c)
    (Real.arsinh (1/Real.sinh (translationLength (classDeck Γ c)/2))) le_rfl
  apply hinj.mono
  intro p hp
  refine ⟨?_,hp.2⟩
  exact buffer_inside_standard_width _ p.1
    (translationLength_pos _ (classDeck_hyperbolic Γ c))
    (by rw [classDeck_length Γ c]; exact hc.trans collarDelta_lt_half.le)
    hp.1

theorem all_short_buffer_coordinates_injective (hfinite:OrbitSurface.area Γ univ≠⊤)
    (c:Classes.Primitive Γ) (hc:c∈allShortClasses Γ hfinite):
    InjOn (actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)))
      ({r:ℝ|oldFermiDensity (translationLength (classDeck Γ c)) r ≤ 6*collarB} ×ˢ Ico (0:ℝ) 1) :=
  short_buffer_coordinates_injective Γ c ((mem_allShortClasses Γ hfinite c).mp hc)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A source-specific wrapper will instantiate the actual primitive cusp
below; this general theorem already allows EVERY nontrivial parabolic. -/
theorem actual_short_buffer_cusp_disjoint
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c:Classes.Primitive Γ) (hc:Classes.length Γ c≤collarDelta)
    (beta:Γ) (hb:|Matrix.trace (beta:SL(2,ℝ)).val|=2) (hbne:beta≠1)
    (e:ℝ) (he:e≤1/4):
    Disjoint (classBufferedRegion Γ c) (WP.Geometry.HyperbolicCusps.cuspRegion Γ e beta):=
  (projected_hyperbolic_cusp_disjoint Γ (classDeck Γ c) beta
    (classDeck_hyperbolic Γ c) hb hbne e he).mono_left (class_buffer_subset_small Γ c hc)

/-- This is the SAME actual cusp atlas and the COMPLETE original short
catalogue. All cusp tails, every six-b collar buffer and all period-one
coordinate injections are produced, rather than supplied as desired fields. -/
theorem source_all_short_collar_cusp_selection
    {Gamma:WP.V5.Local.Representation.SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
    (hfinite:letI:=C.discrete;letI:=C.free;OrbitSurface.area C.lift.group univ≠⊤)
    (e:ℝ) (he:0<e) (hes:e≤1/4):
    letI:=C.discrete
    letI:=C.free
    (∀c:Classes.Primitive C.lift.group,
      c∈allShortClasses C.lift.group hfinite ↔ Classes.length C.lift.group c≤collarDelta) ∧
    (∀c d:Classes.Primitive C.lift.group,c∈allShortClasses C.lift.group hfinite→
      d∈allShortClasses C.lift.group hfinite→c≠d→
      Disjoint (classBufferedRegion C.lift.group c) (classBufferedRegion C.lift.group d)) ∧
    (∀c:Classes.Primitive C.lift.group,c∈allShortClasses C.lift.group hfinite→
      ∀j:Fin C.atlas.count,
      Disjoint (classBufferedRegion C.lift.group c) (range (uniformTail C j e he))) ∧
    (∀i j:Fin C.atlas.count,i≠j→
      Disjoint (range (uniformTail C i e he)) (range (uniformTail C j e he))):=by
  have :=C.discrete
  have :=C.free
  refine ⟨mem_allShortClasses C.lift.group hfinite,
    all_short_buffers_pairwise_disjoint C.lift.group hfinite,?_,uniform_tails_disjoint C e he hes⟩
  intro c hc j
  rw [uniform_tail_range]
  exact actual_short_buffer_cusp_disjoint C.lift.group c
    ((mem_allShortClasses C.lift.group hfinite c).mp hc) (C.atlas.generator j)
    (generator_abs_trace C j) (generator_primitive C j).1 e hes
/-- A complete actual finite buffered family is PRODUCED on the SAME
source quotient, without a finite-area, finite-list, simplicity,
disjointness or coordinate-injectivity hypothesis. Empty cusp and short
catalogues are retained. All original classes at the closed cutoff occur. -/
theorem source_complete_all_short_buffers
    {Gamma:WP.V5.Local.Representation.SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
    (e:ℝ) (he:0<e) (hes:e≤1/4):
    letI:=C.discrete
    letI:=C.free
    ∃s:Finset (Classes.Primitive C.lift.group),
      (∀c,c∈s ↔ Classes.length C.lift.group c≤collarDelta) ∧
      (∀c,c∈s→(primitiveLoop C.lift.group (Classes.representative C.lift.group c)).Simple ∧
        InjOn (actualFermiMap C.lift.group
          (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
          (translationLength (classDeck C.lift.group c)))
          ({r:ℝ|oldFermiDensity (translationLength (classDeck C.lift.group c)) r≤6*collarB} ×ˢ Ico (0:ℝ) 1)) ∧
      (∀c∈s,∀d∈s,c≠d→Disjoint (classBufferedRegion C.lift.group c) (classBufferedRegion C.lift.group d)) ∧
      (∀c∈s,∀j:Fin C.atlas.count,
        Disjoint (classBufferedRegion C.lift.group c) (range (uniformTail C j e he))) ∧
      (∀i j:Fin C.atlas.count,i≠j→
        Disjoint (range (uniformTail C i e he)) (range (uniformTail C j e he))):=by
  have :=C.discrete
  have :=C.free
  let hf:=source_actual_area_finite C
  let s:=allShortClasses C.lift.group hf
  refine ⟨s,mem_allShortClasses C.lift.group hf,?_,?_,?_,uniform_tails_disjoint C e he hes⟩
  · intro c hc
    exact ⟨all_short_actual_loop_simple C.lift.group hf c hc,
      all_short_buffer_coordinates_injective C.lift.group hf c hc⟩
  · intro c hc d hd hne
    exact all_short_buffers_pairwise_disjoint C.lift.group hf c d hc hd hne
  · intro c hc j
    rw [uniform_tail_range]
    exact actual_short_buffer_cusp_disjoint C.lift.group c
      ((mem_allShortClasses C.lift.group hf c).mp hc) (C.atlas.generator j)
      (generator_abs_trace C j) (generator_primitive C j).1 e hes

end WP.V5.Spectral.ShortCollarSelection
