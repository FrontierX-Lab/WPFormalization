import Papers.WP.Proof.Spectral.Huang.AmbientSource.FiniteSpectralSupport
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Transport
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PhysicalContinuousMultiplier

/-! Orthogonal projections transport between the two area isometries of the
same physical quotient. A finite orthonormal span gives its rank-one sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Submodule
open scoped MatrixGroups UpperHalfPlane InnerProductSpace CStarAlgebra

namespace WP.V5.Spectral.HuangContinuous

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem starProjection_conj_eq (U : E ≃ₗᵢ[ℂ] F) (V : Submodule ℂ E) (W : Submodule ℂ F)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hW : V.map U.toLinearEquiv.toLinearMap = W) :
    U.conjStarAlgEquiv V.starProjection = W.starProjection := by
  ext x
  change U (V.starProjection (U.symm x)) = W.starProjection x
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hW]
    exact ⟨_, V.starProjection_apply_mem _, rfl⟩
  · rw [← hW]
    rintro _ ⟨y, hy, rfl⟩
    have h := (Submodule.mem_orthogonal' V _).mp
      (V.sub_starProjection_mem_orthogonal (U.symm x)) y hy
    have hU : x - U (V.starProjection (U.symm x)) =
        U (U.symm x - V.starProjection (U.symm x)) := by simp
    rw [hU]
    change inner ℂ (U _) (U y) = 0
    rw [U.inner_map_map]
    exact h

omit [CompleteSpace E] [CompleteSpace F] in
/-- The projection on a finite orthonormal span is the sum of its actual rank-one maps. -/
theorem starProjection_span_orthonormal {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Orthonormal ℂ u) :
    let V := Submodule.span ℂ (range u)
    let _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range u)
    V.starProjection = ∑ j, InnerProductSpace.rankOne ℂ (u j) (u j) := by
  classical
  intro V hV
  let b := OrthonormalBasis.span hu Finset.univ
  have hSet : (↑(Finset.univ.image u) : Set E) = range u := by
    simp only [Finset.coe_image, Finset.coe_univ, image_univ]
  let b' : OrthonormalBasis (↑(Finset.univ : Finset ι)) ℂ V :=
    b.map (LinearIsometryEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) hSet))
  rw [b'.starProjection_eq_sum_rankOne]
  simp only [b', b, OrthonormalBasis.map_apply, LinearIsometryEquiv.coe_ofEq_apply,
    OrthonormalBasis.span_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ (fun _ => rfl)

end Hilbert

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.ActualDomination
open WP.Geometry.HyperbolicModel

universe u

/-- The original quantitative and canonical quotient isometries agree on
all covering points and consequently induce the same map on physical L². -/
theorem sourceNativeL2Equiv_eq_sourceL2Map (T : QuotientSurface.{u}) (hc : T.domain = univ)
    (h : DeckRegularity T) (l : SL2Lift (Deck (sourceGroup T h)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hΓ : QuotientGeometrySpecification (sourceGroup T h))
    (ha : SourceAreaCompatibility T hc h hΓ) :
    (sourceNativeL2Equiv T hc l).toLinearIsometry = sourceL2Map T hc h l hΓ ha := by
  let e := (WP.V5.Stage1.CoherentLift.sourceIsometry T hc l).toHomeomorph.toMeasurableEquiv
  let e' := (slSourceIsometry T hc h l).toHomeomorph.toMeasurableEquiv
  have hE : e = e' := by
    ext x
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective l.group x
    exact (WP.V5.Stage1.CoherentLift.sourceIsometry_projection T hc l z).trans
      (slSource_projection T hc h l z).symm
  ext f : 1
  let hm := WP.V5.Stage1.CoherentLift.sourceIsometry_area T hc l
  let hm' := slSource_area T hc h l hΓ ha
  change Lp.compMeasurePreservingₗᵢ ℂ e.symm (hm.symm e) f =
    Lp.compMeasurePreservingₗᵢ ℂ e'.symm (hm'.symm e') f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (hm.symm e),
    Lp.coeFn_compMeasurePreserving f (hm'.symm e')] with x hx hy
  exact hx.trans ((congrArg (fun k : ActualPDE.Surface l.group ≃ᵐ T.Point => f (k.symm x))
    hE).trans hy.symm)

end WP.V5.Spectral.HuangContinuous
