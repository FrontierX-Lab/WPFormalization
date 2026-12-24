import Papers.WP.Proof.Spectral.Huang.ActualDomination.SourcePDE
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups
variable (S:QuotientSurface.{u})(hc:S.domain=univ)(h:DeckRegularity S)
  (l:SL2Lift (Deck (sourceGroup S h))) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hΓ:QuotientGeometrySpecification (sourceGroup S h)) (ha:SourceAreaCompatibility S hc h hΓ)

/-- The actual L2 pullback along the already-proved SAME-cover whole-area
isometry. It is constructed, not supplied as a spectral identification field. -/
def sourceL2Map : ActualPDE.L2Space l.group →ₗᵢ[ℂ] Lp ℂ 2 S.area :=
  let e:OrbitSurface l.group ≃ᵐ S.Point:=(slSourceIsometry S hc h l).toHomeomorph.toMeasurableEquiv
  let he:MeasurePreserving e (ActualPDE.surfaceArea l.group) S.area:=slSource_area S hc h l hΓ ha
  Lp.compMeasurePreservingₗᵢ ℂ e.symm (MeasurePreserving.symm e he)

lemma sourceL2Map_toLp (f:ActualPDE.Surface l.group→ℂ)(hf:MemLp f 2 (ActualPDE.surfaceArea l.group)) :
    sourceL2Map S hc h l hΓ ha (hf.toLp f)=
      (sourceRepresentative_memLp S hc h l hΓ ha hf).toLp (sourceRepresentative S hc h l f) := by
  rfl

lemma sourceL2Map_injective : Function.Injective (sourceL2Map S hc h l hΓ ha) :=
  (sourceL2Map S hc h l hΓ ha).injective

section FiniteSpan
variable {E F:Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- A finite actual eigenfamily can be bounded by a genuine finite spanning
family after an injective linear transport. No dimension/count equality is
assumed; the finite cardinality bound is proved by linear algebra. -/
lemma finrank_le_of_image_mem_finite_span {ι:Type*}[Fintype ι]
    (M:E→ₗ[ℂ]F)(hM:Function.Injective M)(V:Submodule ℂ E)(v:ι→F)
    (hV:∀x∈V,M x ∈ Submodule.span ℂ (range v)) :
    Module.finrank ℂ V ≤ Fintype.card ι := by
  let L:V→ₗ[ℂ]Submodule.span ℂ (range v):=
    (M.comp V.subtype).codRestrict _ (fun x=>hV x x.property)
  have hL:Function.Injective L:=by
    intro x y hxy
    apply Subtype.ext
    apply hM
    exact congrArg Subtype.val hxy
  let _ : FiniteDimensional ℂ (Submodule.span ℂ (range v)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range v)
  exact (LinearMap.finrank_le_finrank_of_injective hL).trans (finrank_range_le_card v)
end FiniteSpan

end WP.V5.Spectral.ActualDomination
