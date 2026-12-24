import Papers.WP.Proof.Local.ConformalWitness.RoseCurves.OriginalNonseparation
import Papers.WP.Proof.Local.ConformalWitness.GeodesicPair.ActualPair

/-! Same original endpoint elements, actual primitive axes, and actual short
period bounds. The classifier's arbitrary generators are never substituted. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.RoseCurves

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.BasedLoops
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Task2.CriticalMoving.Joint

/-- The two actual original short loops are metric-positive in the entire
original quotient, by their proved actual no-disk/no-proper-end geometry. -/
theorem original_rose_loops_positive (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    letI := nativeMetric Gamma
    ∀ i, (originalLoop Gamma (a i) (ha i)).PositiveHomotopyLength := by
  let := nativeMetric Gamma
  intro i
  have h := original_rose_loops_exclude_disk_cusp Gamma a ha hf hcross hAlt i
  exact ActualPositive.actual_simple_no_disk_no_end_positive Gamma _ h.1 h.2.2.1 h.2.2.2

/-- ONE coherent lift constructs both axes of the SAME original endpoints.
The whole actual deck equality, free homotopies, Simple and metric minima are
retained; each period is at most its ORIGINAL displacement from I. -/
theorem original_rose_short_primitive_axes (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    letI := nativeMetric Gamma
    ∃ (l : SL2Lift (Deck Gamma)) (hd : DiscreteTopology l.group)
      (hfree : IsCancelSMul l.group ℍ),
      letI := hd
      letI := hfree
      let e := nativeLiftIsometry Gamma l
      ∃ u : Fin 2 → PrimitiveAxis (DeckGroup l.group) univ,
        ∀ i,
          l.equivalence ((deckEquiv l.group).symm (u i).deck) = ⟨a i, ha i⟩ ∧
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).FreelyHomotopic
            (originalLoop Gamma (a i) (ha i)) ∧
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).Simple ∧
          (u i).period ≤ dist UpperHalfPlane.I (a i • UpperHalfPlane.I) ∧
          (∀ b : Deck Gamma, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ ⟨a i, ha i⟩) ∧
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).length =
            ENNReal.ofReal (u i).period ∧
          (∀ g : ClosedLoop (OrbitSurface Gamma),
            (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).UnorientedFreelyHomotopic g →
              ENNReal.ofReal (u i).period ≤ g.length) := by
  let := nativeMetric Gamma
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let hd : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let hfree : IsCancelSMul l.group ℍ := CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  have hex (i : Fin 2) :
      ∃ u : PrimitiveAxis (DeckGroup l.group) univ,
        l.equivalence ((deckEquiv l.group).symm u.deck) = ⟨a i, ha i⟩ ∧
        (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group u)).FreelyHomotopic
          (originalLoop Gamma (a i) (ha i)) ∧
        (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group u)).Simple ∧
        u.period ≤ dist UpperHalfPlane.I (a i • UpperHalfPlane.I) ∧
        (∀ b : Deck Gamma, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ ⟨a i, ha i⟩) ∧
        (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group u)).length =
          ENNReal.ofReal u.period ∧
        (∀ g : ClosedLoop (OrbitSurface Gamma),
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group u)).UnorientedFreelyHomotopic g →
            ENNReal.ofReal u.period ≤ g.length) := by
    let f := originalLoop Gamma (a i) (ha i)
    let f' := SourceLoops.mapLoop e.symm f
    have hsimple := (original_rose_loops_exclude_disk_cusp Gamma a ha hf hcross hAlt i).1
    have hs : f'.Simple := (SourceLoops.mapLoop_simple_iff e.symm f).mpr hsimple
    have hp : f'.PositiveHomotopyLength :=
      (SourceLoops.mapLoop_positiveHomotopyLength_iff e.symm f).mpr
        (original_rose_loops_positive Gamma a ha hf hcross hAlt i)
    let gamma : l.group := l.equivalence.symm ⟨a i, ha i⟩
    let F : C(unitInterval, ℍ) := ⟨BasedLoops.segment (a i), continuous_segment.comp (continuous_const.prodMk continuous_id)⟩
    have hact (z : ℍ) : (gamma : SL(2, ℝ)) • z = a i • z := by
      have hh := CoherentLift.lift_action (Deck Gamma) l gamma z
      simpa only [gamma, MulEquiv.apply_symm_apply] using hh.symm
    have hF : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ F = f'.map := by
      funext t
      apply e.injective
      exact (nativeLift_projection Gamma l (F t)).trans (e.apply_symm_apply (f.map t)).symm
    have hend : F 1 = (gamma : SL(2, ℝ)) • F 0 := by
      change BasedLoops.segment (a i) 1 = (gamma : SL(2, ℝ)) • BasedLoops.segment (a i) 0
      rw [segment_zero, segment_one, hact]
    have hg := FreeLoops.hyperbolic_of_positiveHomotopyLength l.group f' hp F hF gamma hend
    have hprim := FreeLoops.primitive_of_simple_hyperbolic_lift l.group f' hs F
      (congrFun hF) gamma hend hg
    let u := primitiveAxis l.group gamma hg hprim
    obtain ⟨H⟩ := FreeLoops.freelyHomotopic_primitiveLoop_of_lift l.group f' F hF gamma hend hg hprim
    refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change l.equivalence ((deckEquiv l.group).symm (deckEquiv l.group gamma)) = _
      rw [MulEquiv.symm_apply_apply]
      exact l.equivalence.apply_symm_apply ⟨a i, ha i⟩
    · have hh := SourceLoops.mapLoop_freelyHomotopic e (show (FreeLoops.primitiveLoop l.group u).FreelyHomotopic f' from ⟨H.symm⟩)
      simpa only [f', SourceLoops.mapLoop_mapLoop_symm] using hh
    · exact (SourceLoops.mapLoop_simple_iff e _).mpr
        (FreeLoops.primitiveLoop_simple_of_simple_lift l.group f' hs F (congrFun hF) gamma hend hg hprim)
    · change translationLength gamma ≤ _
      simpa only [hact] using translationLength_le_displacement (gamma : SL(2, ℝ)) UpperHalfPlane.I
    · intro b m hm heq
      apply hprim (l.equivalence.symm b) m hm
      apply l.equivalence.injective
      simpa only [map_pow, MulEquiv.apply_symm_apply, gamma] using heq
    · exact (SourceLoops.mapLoop_length e _).trans (FreeLoops.primitiveLoop_length l.group u)
    · exact GeodesicPair.mapLoop_length_minimum e _ u.period
        (FreeLoops.primitiveLoop_length_minimal l.group u)
  choose u hu using hex
  exact ⟨l, hd, hfree, u, hu⟩

/-- The ORIGINAL lifted screen gives precisely the displacement used above. -/
theorem rootScreen_displacement_le (n : ℕ) (a : PSL2) (h : rootScreen n a) :
    dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ (n : ℝ) := by
  simpa only [segment_one, dist_comm] using h 1

end WP.V5.Local.ConformalWitness.RoseCurves
