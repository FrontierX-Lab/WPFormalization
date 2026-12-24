import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.ActualRayChart
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.CrossingTransport

/-! OWN original quotient CrossAt from its actual signed geometric germs. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.RoseCrossing

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.RibbonOrder
open WP.V5.Local.ConformalWitness.RootSectors WP.V5.Local.ConformalWitness.RoseCurves
open WP.V5.Local.ConformalWitness.IntersectionCandidate

/-- Two actual open coordinate embeddings with whole local trace equations
supply CrossAt on the original ambient topology. No chart existence is a field. -/
theorem crossAt_of_open_coordinates {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    (F : U → X) (hF : IsOpenEmbedding F) (J : U → ℝ × ℝ) (hJ : IsOpenEmbedding J)
    (q : U) (hq : J q = (0, 0)) (C D : Set X)
    (hgraph : ∀ u, (F u ∈ C ↔ (J u).2 = 0) ∧ (F u ∈ D ↔ (J u).1 = 0)) :
    CrossAt C D (F q) := by
  let : Nonempty U := ⟨q⟩
  let A := hF.toOpenPartialHomeomorph F
  let B := hJ.toOpenPartialHomeomorph J
  let E := A.symm.trans B
  have hleft (u : U) : A.symm (F u) = u := hF.toOpenPartialHomeomorph_left_inv F
  have hB (u : U) : B u = J u := congrFun (hJ.toOpenPartialHomeomorph_apply J) u
  have hBsource : B.source = univ := hJ.toOpenPartialHomeomorph_source J
  refine ⟨E, ?_, ?_, ?_⟩
  · change F q ∈ A.target ∧ A.symm (F q) ∈ B.source
    exact ⟨by simpa only [A, hF.toOpenPartialHomeomorph_target F] using mem_range_self q,
      by rw [hBsource]; exact mem_univ _⟩
  · change B (A.symm (F q)) = (0, 0)
    rw [hleft, hB]
    exact hq
  · intro x hx
    change x ∈ A.target ∧ A.symm x ∈ B.source at hx
    have hr : x ∈ range F := by
      simpa only [A, hF.toOpenPartialHomeomorph_target F] using hx.1
    have he : F (A.symm x) = x := hF.toOpenPartialHomeomorph_right_inv F hr
    change (x ∈ C ↔ (B (A.symm x)).2 = 0) ∧ (x ∈ D ↔ (B (A.symm x)).1 = 0)
    have hh := hgraph (A.symm x)
    rw [he] at hh
    simpa only [hB] using hh

/-- The original four distinct alternating germs are calibrated by the true
circle/plane homeomorphism and the ORIGINAL open quotient disk. Each WHOLE
local curve is identified with its coordinate axis. -/
theorem original_rose_crossAt (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    CrossAt (range (projectedSegment Gamma (a 0)))
      (range (projectedSegment Gamma (a 1))) (root Gamma) := by
  obtain ⟨r, hr, hB, hF, hzero, hgraph⟩ :=
    exists_actual_individual_ray_chart Gamma a ha hf hcross hAlt
  obtain ⟨ed, _, he2, heB, _, x, y, z, hx, hy, hz, hxy, hyz⟩ :=
    exists_calibrated_enumeration hAlt
  let p := dartCircle a hAlt (0, false)
  let q0 := nonpoleDartCircle a hAlt x
  let q1 := nonpoleDartCircle a hAlt y
  let q2 := nonpoleDartCircle a hAlt z
  let h := calibrateCircle p q0 q1 q2 hxy hyz
  let R := radialPlaneHomeomorph h
  let F := projection Gamma ∘ diskLift r hB
  let J : ball (0 : ℂ) r → ℝ × ℝ := fun w => Complex.equivRealProdCLM (R w.val)
  let q : ball (0 : ℂ) r := ⟨0, by simpa only [mem_ball, dist_self] using hr⟩
  have hJ : IsOpenEmbedding J :=
    (Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp R.isOpenEmbedding).comp
      isOpen_ball.isOpenEmbedding_subtypeVal
  have hJ0 : J q = (0, 0) := by
    change Complex.equivRealProdCLM (radialPlaneHomeomorph h 0) = (0, 0)
    rw [radialPlaneHomeomorph_zero]
    rfl
  have hq1 : q1.val = dartCircle a hAlt (0, true) := by
    change dartCircle a hAlt y.val = _
    rw [hy, he2]
  have hbool (w : ℂ) (i : Fin 2) :
      (∃ b : Bool, w ∈ positiveRay (dartCircle a hAlt (i, b))) ↔
        w ∈ positiveRay (dartCircle a hAlt (i, false)) ∪
          positiveRay (dartCircle a hAlt (i, true)) := by
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro (hb | hb)
      · exact ⟨false, hb⟩
      · exact ⟨true, hb⟩
  have hlocal (w : ball (0 : ℂ) r) :
      (F w ∈ range (projectedSegment Gamma (a 0)) ↔ (J w).2 = 0) ∧
      (F w ∈ range (projectedSegment Gamma (a 1)) ↔ (J w).1 = 0) := by
    constructor
    · change F w ∈ _ ↔ (radialPlaneHomeomorph h w.val).im = 0
      rw [hgraph w 0, hbool]
      have hh := calibrated_horizontal_iff p q0 q1 q2 hxy hyz w.val
      simpa only [p, hq1] using hh
    · change F w ∈ _ ↔ (radialPlaneHomeomorph h w.val).re = 0
      rw [hgraph w 1, hbool]
      have hh := calibrated_vertical_iff p q0 q1 q2 hxy hyz w.val
      have hxC : q0.val = dartCircle a hAlt (ed 1) := congrArg (dartCircle a hAlt) hx
      have hzC : q2.val = dartCircle a hAlt (ed 3) := congrArg (dartCircle a hAlt) hz
      rw [hxC, hzC] at hh
      rcases heB with ⟨he1, he3⟩ | ⟨he1, he3⟩
      · simpa only [he1, he3] using hh
      · simpa only [he1, he3, union_comm] using hh
  have hc := crossAt_of_open_coordinates F hF J hJ q hJ0
    (range (projectedSegment Gamma (a 0))) (range (projectedSegment Gamma (a 1))) hlocal
  have hzroot : F q = root Gamma := hzero
  exact hzroot ▸ hc

/-- Singleton intersection and the proved OWN original local chart jointly
supply actual SingleCrossing for the SAME short original ClosedLoops. -/
theorem original_rose_singleCrossing (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    SingleCrossing (originalLoop Gamma (a 0) (ha 0)) (originalLoop Gamma (a 1) (ha 1)) :=
  ⟨root Gamma, original_trace_intersection Gamma a ha hcross,
    original_rose_crossAt Gamma a ha hf hcross hAlt⟩

end WP.V5.Local.ConformalWitness.RoseCrossing
