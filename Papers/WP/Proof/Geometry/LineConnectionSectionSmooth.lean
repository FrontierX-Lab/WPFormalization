import Papers.WP.Proof.Geometry.LineCurvatureDifference

/-! The standard Mathlib smooth-connection class follows from the true local
coefficients. The existing total-space topology and Hom bundle are unchanged. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy
open Bundle Set Filter

def scalarToHyperplaneModel : ℂ →L[ℝ] hyperplaneModel :=
  (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).toContinuousLinearMap.restrictScalars ℝ

@[simp] theorem scalarToHyperplaneModel_apply (a z : ℂ) :
    scalarToHyperplaneModel a z = z * a := rfl

theorem localCoefficient_smooth (s : ∀ p, HyperplaneFiber p)
    (hs : ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞
      (fun q => (⟨q,s q⟩ : HyperplaneTotal))) (i : Bool) :
    ContDiff ℝ ∞ (hyperplaneLocalCoefficient i s) := by
  have hc := (hyperplaneCoefficient_real_smoothOn i).comp
    ((hs.comp (pointPatch_real_smooth i)).contMDiffOn (s := Set.univ))
    (fun z _ => pointPatch_mem_lineChart i z)
  exact (contMDiffOn_univ.mp hc).contDiff

def connectionSectionLocalLinear (D : Connection) (i : Bool)
    (s : ∀ p, HyperplaneFiber p) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (hyperplaneLocalCoefficient i s) z +
    hyperplaneLocalCoefficient i s z • connectionChartLinear D i z

theorem connectionSectionLocalLinear_smooth (D : Connection) (i : Bool)
    (hA : ContDiff ℝ ∞ (connectionChartLinear D i))
    (s : ∀ p, HyperplaneFiber p)
    (hs : ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞
      (fun q => (⟨q,s q⟩ : HyperplaneTotal))) :
    ContDiff ℝ ∞ (connectionSectionLocalLinear D i s) := by
  have hc := localCoefficient_smooth s hs i
  exact (hc.fderiv_right (m := ∞) (by simp)).add (hc.smul hA)

theorem connectionSectionLocalLinear_apply (D : Connection) (i : Bool)
    (s : ∀ p, HyperplaneFiber p) (z v : ℂ) :
    connectionSectionLocalLinear D i s z v =
      localOperator D i (hyperplaneLocalCoefficient i s) z v := by
  simp only [connectionSectionLocalLinear,localOperator,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

theorem hyperplane_model_coordinate (i : Bool) (q : PLine)
    (hq : q ∈ (lineChart i).source) (u : HyperplaneFiber q) :
    (hyperplaneTrivialization i).continuousLinearMapAt ℝ q u =
      scalarToHyperplaneModel (hyperplaneFiberEquiv i q hq u) := by
  apply ContinuousLinearMap.ext_ring
  rw [Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ (by simpa using hq)]
  change hyperplaneChartCoefficient i ⟨q,u⟩ = _
  rw [hyperplaneChartCoefficient_eq i _ hq]
  simp

theorem chart_derivative_in_tangent_coordinates (i : Bool) (p q : PLine) :
    inTangentCoordinates projectiveRealModel 𝓘(ℝ,ℂ) id (lineChart i)
      (fun q => mfderiv projectiveRealModel 𝓘(ℝ,ℂ) (lineChart i) q) p q =
      (mvfderiv projectiveRealModel (lineChart i) q).comp
        ((trivializationAt ℂ (TangentSpace projectiveRealModel) p).symmL ℝ q) := by
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

theorem connection_hom_coordinates (D : Connection) (hD : ComplexCompatible D)
    (s : ∀ p, HyperplaneFiber p) (p q : PLine)
    (hq : q ∈ (lineChart (preferredChart p)).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) q) :
    ContinuousLinearMap.inCoordinates ℂ (TangentSpace projectiveRealModel)
      hyperplaneModel HyperplaneFiber p q p q (D s q) =
      scalarToHyperplaneModel.comp
        ((connectionSectionLocalLinear D (preferredChart p) s
          (lineChart (preferredChart p) q)).comp
          (inTangentCoordinates projectiveRealModel 𝓘(ℝ,ℂ) id (lineChart (preferredChart p))
            (fun q => mfderiv projectiveRealModel 𝓘(ℝ,ℂ) (lineChart (preferredChart p)) q) p q)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.inCoordinates,preferred_hyperplane_trivialization,
    ContinuousLinearMap.comp_apply,hyperplane_model_coordinate _ _ hq,
    chart_derivative_in_tangent_coordinates]
  rw [connectionSectionLocalLinear_apply, connection_actual_local D hD _ s q hq hs]

theorem connection_section_smooth (D : Connection) (hD : ComplexCompatible D)
    (hA : ∀ i, ContDiff ℝ ∞ (connectionChartLinear D i))
    (s : ∀ p, HyperplaneFiber p)
    (hs : ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞
      (fun q => (⟨q,s q⟩ : HyperplaneTotal))) :
    ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,ℂ →L[ℝ] hyperplaneModel)) ∞
      (fun p => (⟨p,D s p⟩ : TotalSpace (ℂ →L[ℝ] hyperplaneModel)
        (fun p => TangentSpace projectiveRealModel p →L[ℝ] HyperplaneFiber p))) := by
  intro p
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let i := preferredChart p
  have hp := preferredChart_mem p
  have hc : ContMDiffAt projectiveRealModel 𝓘(ℝ,ℂ) ∞ (lineChart i) p :=
    contMDiffAt_of_mem_maximalAtlas (lineChart_real_mem_maximalAtlas i) hp
  have hd := hc.mfderiv_const (m := ∞) (by simp)
  have hL := ((connectionSectionLocalLinear_smooth D i (hA i) s hs).contMDiff.contMDiffAt).comp p hc
  have h := (contMDiffAt_const (c := scalarToHyperplaneModel)).clm_comp (hL.clm_comp hd)
  apply h.congr_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
  exact connection_hom_coordinates D hD s p q hq (hs.mdifferentiableAt (by simp))

/-- This constructs Mathlib's original class, with no substitute regularity predicate. -/
theorem smoothConnectionOfCoefficients (D : Connection) (hD : ComplexCompatible D)
    (hA : ∀ i, ContDiff ℝ ∞ (connectionChartLinear D i)) :
    CovariantDerivative.ContMDiffCovariantDerivative D ∞ := by
  refine ⟨⟨?_⟩⟩
  intro s hs
  apply (connection_section_smooth D hD hA s ?_).contMDiffOn
  simpa using contMDiffOn_univ.mp hs

end WP.Geometry.LineConnection
