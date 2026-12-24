import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonDevelopingAreaExtension

/-! The original marking identifies punctured developing measures with
closed measures assigning zero mass to the marked point. -/

noncomputable section

open scoped ENNReal MatrixGroups UpperHalfPlane Topology

namespace WP.V5.GenuineChildCut

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.Topology.CanonicalOrientableEuler
open LeanEval.Topology.ClassificationOfSurfaces

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (p : ℕ) (F : Model p 0 ≃ₜ OrbitSurface Γ)
variable [MeasurableSpace (ActualClosedPuncturedPolygon p)]
  [BorelSpace (ActualClosedPuncturedPolygon p)]

local notation "X" => ActualClosedPuncturedPolygon p

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original closed pushforward preserves total developing area. -/
theorem actualWPClosedPolygonExtendDevelopingArea_univ (μ : Measure X) :
    actualWPClosedPolygonExtendDevelopingArea Γ p F μ univ = μ univ := by
  have hf : Measurable (fun x : X => F x.val) :=
    (F.continuous.comp continuous_subtype_val).measurable
  rw [actualWPClosedPolygonExtendDevelopingArea, Measure.map_apply hf MeasurableSet.univ,
    preimage_univ]

omit [IsCancelSMul Γ ℍ] in
/-- Along the original marking, taking the closed pushforward and pulling
back to the original punctured polygon recovers every Borel measure. -/
theorem actualWPClosedPolygonComapExtendDevelopingArea
    (o : ℍ) (ho : F (actualClosedPolygonCenter p) = OrbitSurface.projection Γ o)
    (μ : Measure X) :
    Measure.comap (fun x : X => F x.val)
      (actualWPClosedPolygonExtendDevelopingArea Γ p F μ) = μ := by
  let E : X ≃ₜ {x : OrbitSurface Γ // x ≠ OrbitSurface.projection Γ o} :=
    F.subtype (fun x => by
      rw [← ho]
      exact not_congr F.injective.eq_iff.symm)
  have hS : MeasurableSet {x : OrbitSurface Γ | x ≠ OrbitSurface.projection Γ o} :=
    (measurableSet_singleton (OrbitSurface.projection Γ o)).compl
  have hf : MeasurableEmbedding (fun x : X => F x.val) :=
    (MeasurableEmbedding.subtype_coe hS).comp E.toMeasurableEquiv.measurableEmbedding
  exact hf.comap_map μ

/-- The normalized closed developing measure keeps exactly the Borel
area measured on the original punctured surface. -/
def actualWPClosedPolygonDevelopingAreaEquiv
    (o : ℍ) (ho : F (actualClosedPolygonCenter p) = OrbitSurface.projection Γ o) :
    Measure X ≃ {ν : Measure (OrbitSurface Γ) // ν {OrbitSurface.projection Γ o} = 0} where
  toFun μ := ⟨actualWPClosedPolygonExtendDevelopingArea Γ p F μ,
    actualWPClosedPolygonExtendDevelopingArea_markedPoint_zero Γ p F o ho μ⟩
  invFun ν := Measure.comap (fun x : X => F x.val) ν.val
  left_inv μ := actualWPClosedPolygonComapExtendDevelopingArea Γ p F o ho μ
  right_inv ν := Subtype.ext
    (actualWPClosedPolygonExtendDevelopingArea_comap Γ p F o ho ν.val ν.property)

/-- Total area convergence on the original punctured polygon implies
convergence of the extended measures to the intrinsic closed area. -/
theorem actualWPClosedPolygonExtendDevelopingArea_total_tendsto
    {H : Type*} {l : Filter H} (μ : H → Measure X)
    (h : Tendsto (fun t => (μ t univ).toReal) l (𝓝 ((OrbitSurface.area Γ) univ).toReal)) :
    Tendsto (fun t => (actualWPClosedPolygonExtendDevelopingArea Γ p F (μ t) univ).toReal) l
      (𝓝 ((OrbitSurface.area Γ) univ).toReal) := by
  simpa only [actualWPClosedPolygonExtendDevelopingArea_univ] using h

end WP.V5.GenuineChildCut
