import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualSimpleTubeReflection
import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualTrimmedPieceDomain
import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualFermiHalfCutDomain

/-! The actual outer annulus lies in the interior of the SAME ambient
collar-complement mask. Smaller-tube reflection prevents another lift of
its own axis from re-entering the collar; disjoint standard collars exclude
every other member of the entire original finite cut. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open WP.Geometry.HyperbolicCollar FreeLoops

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actual_class_Fermi_standard_tube (c : Classes.Primitive Gamma) (x : ℍ)
    (hx : |(actualPrimitiveFermiChart Gamma c x).1| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    OrbitSurface.projection Gamma x ∈ {p | infDist p (Classes.trace Gamma c) <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))} := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  rw [show Classes.trace Gamma c = OrbitSurface.projection Gamma '' range u.axis from rfl,
    representedAxis_projected_trace_eq Gamma u gamma hgamma hdeck,
    show Classes.length Gamma c = translationLength gamma from
      representedAxis_period_eq Gamma u gamma hdeck]
  rw [← projection_image_metric_tube Gamma _ (range_nonempty _)]
  refine ⟨x, ?_, rfl⟩
  change infDist x (range (hyperbolicAxis gamma hgamma)) < _
  rw [actual_upstairs_distance_Fermi]
  have he : Classes.length Gamma c = translationLength gamma :=
    representedAxis_period_eq Gamma u gamma hdeck
  rwa [← he]

theorem actual_class_Fermi_outside_trimming (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (b : ℝ) (hb : Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (x : ℍ)
    (hx : |(actualPrimitiveFermiChart Gamma c x).1| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (hr : physicalTrimmingRadius (Classes.length Gamma c) b ≤
      |(actualPrimitiveFermiChart Gamma c x).1|) :
    OrbitSurface.projection Gamma x ∉ actualPrimitiveTrimmingCollar Gamma c b := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper := representedAxis_period_eq Gamma u gamma hdeck
  have htrace := representedAxis_projected_trace_eq Gamma u gamma hgamma hdeck
  have hlength : Classes.length Gamma c = translationLength gamma := hper
  have hw := physical_trimming_outer_unit_lt_standard (Classes.length Gamma c) b
    (Classes.length_pos Gamma c) hb hsmall
  have hR : physicalTrimmingRadius (Classes.length Gamma c) b ≤
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by
    rw [← hlength]
    linarith only [hw]
  have hx' : |(axialFermiChart gamma hgamma x).1| <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by
    rw [← hlength]
    exact hx
  have h := actual_simple_Fermi_outside_subtube Gamma (primitiveLoop Gamma u)
    (primitiveLoop_simple_of_period_inj Gamma u hs) (primitiveLift Gamma u)
    (fun _ => rfl) gamma (primitiveLift_endpoints Gamma u) hgamma _ hR x hx' hr
  change OrbitSurface.projection Gamma x ∉ {p | infDist p
    (OrbitSurface.projection Gamma '' range u.axis) < _}
  rwa [htrace]

theorem actual_class_outer_annulus_trimmed_interior
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (c : Classes.Primitive Gamma) (hc : c ∈ F) (x : ℍ)
    (hx : |(actualPrimitiveFermiChart Gamma c x).1| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (hr : physicalTrimmingRadius (Classes.length Gamma c) b <
      |(actualPrimitiveFermiChart Gamma c x).1|) :
    OrbitSurface.projection Gamma x ∈ interior (actualTrimmedAmbient Gamma F b) := by
  let R := physicalTrimmingRadius (Classes.length Gamma c) b
  let w := Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))
  let U : Set ℍ := {y | R < |(actualPrimitiveFermiChart Gamma c y).1| ∧
    |(actualPrimitiveFermiChart Gamma c y).1| < w}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const
      ((actualPrimitiveFermiChart Gamma c).continuous.fst.abs)).inter
      (isOpen_lt ((actualPrimitiveFermiChart Gamma c).continuous.fst.abs) continuous_const)
  have hU : OrbitSurface.projection Gamma '' U ⊆ actualTrimmedAmbient Gamma F b := by
    rintro p ⟨y, hy, rfl⟩ hrem
    obtain ⟨d, hrem⟩ := mem_iUnion.mp hrem
    obtain ⟨hdF, hdrem⟩ := mem_iUnion.mp hrem
    by_cases hdc : d = c
    · subst d
      exact actual_class_Fermi_outside_trimming Gamma c (hs c hc) b (hb c hc)
        hsmall y hy.2 hy.1.le hdrem
    · have hdisj := primitiveAxis_standard_collars_disjoint Gamma
        (Classes.representative Gamma c) (Classes.representative Gamma d)
        (primitiveLoop_simple_of_period_inj Gamma _ (hs c hc))
        (primitiveLoop_simple_of_period_inj Gamma _ (hs d hdF))
        (hd c hc d hdF (Ne.symm hdc))
      have hw := physical_trimming_outer_unit_lt_standard (Classes.length Gamma d) b
        (Classes.length_pos Gamma d) (hb d hdF) hsmall
      have hdin : OrbitSurface.projection Gamma y ∈ {q | infDist q (Classes.trace Gamma d) <
          Real.arsinh (1 / Real.sinh (Classes.length Gamma d / 2))} := by
        change infDist _ _ < _ at hdrem ⊢
        exact hdrem.trans (by linarith only [hw])
      exact disjoint_left.mp hdisj (actual_class_Fermi_standard_tube Gamma c y hy.2) hdin
  exact mem_interior.mpr ⟨OrbitSurface.projection Gamma '' U, hU,
    (OrbitSurface.isOpenQuotientMap_projection Gamma).isOpenMap _ hopen,
    ⟨x, ⟨hr, hx⟩, rfl⟩⟩

end WP.V5.Stage1.FermiCollar
