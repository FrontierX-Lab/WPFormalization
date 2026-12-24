import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.PrimitiveEmbeddedHarmonic

/-! A true complex-linear function on the ORIGINAL ambient quotient. On
EACH actual standard collar it is the constructed harmonic interpolation;
outside their union it is the value on the original cut-complement component.
The collar selected by the definition is proved unique geometrically. -/

noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops
open FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

def actualPrimitiveEmbeddedHarmonicMap (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (R : ℝ) :
    (ℂ × ℂ) →ₗ[ℂ] (classCollar Gamma c → ℂ) where
  toFun a := actualPrimitiveEmbeddedHarmonic Gamma c hs R a.1 a.2
  map_add' a b := by
    funext x
    let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
    unfold actualPrimitiveEmbeddedHarmonic actualEmbeddedHarmonicTrial
    exact congrFun ((actualCyclicHarmonicTrialMap (classDeck Gamma c)
      (classDeck_hyperbolic Gamma c) R).map_add a b) _
  map_smul' a b := by
    funext x
    let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
    unfold actualPrimitiveEmbeddedHarmonic actualEmbeddedHarmonicTrial
    exact congrFun ((actualCyclicHarmonicTrialMap (classDeck Gamma c)
      (classDeck_hyperbolic Gamma c) R).map_smul a b) _

variable (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

include hs hd in
theorem original_cut_classCollars_disjoint :
    Pairwise fun c d : F => Disjoint (classCollar Gamma c.val) (classCollar Gamma d.val) := by
  intro c d hne
  exact primitiveAxis_standard_collars_disjoint Gamma
    (Classes.representative Gamma c.val) (Classes.representative Gamma d.val)
    (original_class_loop_simple Gamma c.val (hs c.val c.property))
    (original_class_loop_simple Gamma d.val (hs d.val d.property))
    (hd c.val c.property d.val d.property (fun he => hne (Subtype.ext he)))

open Classical in
def actualGlobalStarTrial (R : F → ℝ) (a : Components Gamma F → ℂ)
    (x : OrbitSurface Gamma) : ℂ :=
  if hx : ∃ c : F, x ∈ classCollar Gamma c.val then
    let c := Classical.choose hx
    actualPrimitiveEmbeddedHarmonic Gamma c.val (hs c.val c.property) (R c)
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1))
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1))
      ⟨x, Classical.choose_spec hx⟩
  else actualCoreBaseline Gamma F a x

def actualGlobalStarTrialMap (R : F → ℝ) :
    (Components Gamma F → ℂ) →ₗ[ℂ] (OrbitSurface Gamma → ℂ) where
  toFun a := actualGlobalStarTrial Gamma F hs hd R a
  map_add' a b := by
    classical
    funext x
    change actualGlobalStarTrial Gamma F hs hd R (a + b) x =
      actualGlobalStarTrial Gamma F hs hd R a x + actualGlobalStarTrial Gamma F hs hd R b x
    unfold actualGlobalStarTrial
    split_ifs with hx
    · exact congrFun ((actualPrimitiveEmbeddedHarmonicMap Gamma (Classical.choose hx).val
        (hs _ (Classical.choose hx).property) _).map_add
        (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (Classical.choose hx, true)).1),
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (Classical.choose hx, false)).1))
        (b (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (Classical.choose hx, true)).1),
          b (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (Classical.choose hx, false)).1))) _
    · exact congrFun ((actualCoreBaselineMap Gamma F).map_add a b) x
  map_smul' t a := by
    classical
    funext x
    change actualGlobalStarTrial Gamma F hs hd R (t • a) x =
      t * actualGlobalStarTrial Gamma F hs hd R a x
    unfold actualGlobalStarTrial
    split_ifs with hx
    · exact congrFun ((actualPrimitiveEmbeddedHarmonicMap Gamma (Classical.choose hx).val
        (hs _ (Classical.choose hx).property) _).map_smul t
        (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (Classical.choose hx, true)).1),
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (Classical.choose hx, false)).1))) _
    · exact congrFun ((actualCoreBaselineMap Gamma F).map_smul t a) x

theorem actualGlobalStarTrial_on_collar (R : F → ℝ) (a : Components Gamma F → ℂ)
    (c : F) (x : classCollar Gamma c.val) :
    actualGlobalStarTrial Gamma F hs hd R a x.val =
      actualPrimitiveEmbeddedHarmonic Gamma c.val (hs c.val c.property) (R c)
        (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1))
        (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)) x := by
  classical
  have hx : ∃ d : F, x.val ∈ classCollar Gamma d.val := ⟨c, x.property⟩
  have hc : Classical.choose hx = c := by
    by_contra hn
    exact Set.disjoint_left.mp (original_cut_classCollars_disjoint Gamma F hs hd hn)
      (Classical.choose_spec hx) x.property
  unfold actualGlobalStarTrial
  simp only [dite_eq_left hx]
  let K (y : Σ d : F, classCollar Gamma d.val) : ℂ :=
    actualPrimitiveEmbeddedHarmonic Gamma y.1.val (hs y.1.val y.1.property) (R y.1)
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (y.1, true)).1))
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (y.1, false)).1)) y.2
  change K ⟨Classical.choose hx, ⟨x.val, Classical.choose_spec hx⟩⟩ = K ⟨c, x⟩
  apply congrArg K
  apply Sigma.ext hc
  exact (Subtype.heq_iff_coe_eq (fun y => by
    change y ∈ classCollar Gamma (Classical.choose hx).val ↔ y ∈ classCollar Gamma c.val
    rw [hc])).mpr rfl

theorem actualGlobalStarTrial_outside_collars (R : F → ℝ) (a : Components Gamma F → ℂ)
    (x : OrbitSurface Gamma) (hx : ∀ c : F, x ∉ classCollar Gamma c.val) :
    actualGlobalStarTrial Gamma F hs hd R a x = actualCoreBaseline Gamma F a x := by
  classical
  exact dite_eq_right (by simpa only [not_exists] using hx)

theorem actualGlobalStarTrial_continuousOn_collar (R : F → ℝ) (a : Components Gamma F → ℂ)
    (c : F) (hR : 0 < R c) :
    ContinuousOn (actualGlobalStarTrial Gamma F hs hd R a) (classCollar Gamma c.val) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (actualPrimitiveEmbeddedHarmonic_continuous Gamma c.val (hs c.val c.property)
    (R c) hR _ _).congr (fun x => (actualGlobalStarTrial_on_collar Gamma F hs hd R a c x).symm)

theorem actualGlobalStarTrial_primitive_frame (R : F → ℝ) (a : Components Gamma F → ℂ)
    (c : F) (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2))) :
    actualGlobalStarTrial Gamma F hs hd R a
        (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm x)) =
      clampedComplexHarmonic (R c)
        (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1))
        (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)) x := by
  let := cyclic_discreteTopology (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val)
  have hz : OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm x) ∈
      classCollar Gamma c.val := by
    rw [← actual_standard_cyclic_collar_eq_classCollar]
    have he : (actualPrimitiveFermiChart Gamma c.val).symm x =
        conjugator (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) •
          fermiPoint x.1 (translationLength (classDeck Gamma c.val) * x.2) := by
      apply (actualPrimitiveFermiChart Gamma c.val).injective
      exact ((actualPrimitiveFermiChart Gamma c.val).apply_symm_apply x).trans
        (axialFermiChart_frame (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) x).symm
    rw [he]
    exact actual_standard_collar_frame_mem Gamma _ _ x
      (by simpa only [original_class_deck_length] using hx)
  exact (actualGlobalStarTrial_on_collar Gamma F hs hd R a c ⟨_, hz⟩).trans
    (actualPrimitiveEmbeddedHarmonic_frame Gamma c.val (hs c.val c.property) (R c) _ _ x hx hz)

end WP.V5.Stage1.FermiCollar
