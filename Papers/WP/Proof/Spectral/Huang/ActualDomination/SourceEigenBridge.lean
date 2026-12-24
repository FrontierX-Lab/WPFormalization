import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.SourcePullback
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.ClassicalRegularity
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant

/-! Source representatives of actual eigenvectors and the inverse transport.
All equalities of functions in the Hilbert spaces use the whole area isometry. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel WP.V5.Spectral.SourceEigenfunctionRealization
open scoped UpperHalfPlane MatrixGroups

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (h : DeckRegularity S)
  (l : SL2Lift (Deck (sourceGroup S h))) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hΓ : QuotientGeometrySpecification (sourceGroup S h)) (ha : SourceAreaCompatibility S hc h hΓ)
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))

theorem exists_sourceEigenvector {x : ActualPDE.L2Space l.group} {ell : ℝ}
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) :
    ∃ φ : S.Point → ℂ, ∃ hp : HyperbolicL2Eigenfunction S φ ell,
      hp.1.toLp φ = sourceL2Map S hc h l hΓ ha x := by
  have he : x ∈ ActualPDE.eigenL2Vectors l.group ell := by
    rw [← ActualOperator.eigenspace_carrier_eq_pde l.group hG ell]
    exact hx
  obtain ⟨f, hf, rfl⟩ := he
  exact ⟨_, actual_eigensection_source_pde S hc h l hΓ ha ell f hf,
    (sourceL2Map_toLp S hc h l hΓ ha f hf.1.2).symm⟩

open Classical in
def sourceEigenvector (x : ActualPDE.L2Space l.group) (ell : ℝ) : S.Point → ℂ :=
  if hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell then
    (exists_sourceEigenvector S hc h l hΓ ha hG hx).choose
  else 0

variable {x y : ActualPDE.L2Space l.group} {ell mu : ℝ}

private theorem sourceEigenvector_spec
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) :
    ∃ hp : HyperbolicL2Eigenfunction S (sourceEigenvector S hc h l hΓ ha hG x ell) ell,
      hp.1.toLp (sourceEigenvector S hc h l hΓ ha hG x ell) = sourceL2Map S hc h l hΓ ha x := by
  unfold sourceEigenvector
  rw [dite_eq_left hx]
  exact (exists_sourceEigenvector S hc h l hΓ ha hG hx).choose_spec

theorem sourceEigenvector_equation
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) :
    HyperbolicL2Eigenfunction S (sourceEigenvector S hc h l hΓ ha hG x ell) ell :=
  (sourceEigenvector_spec S hc h l hΓ ha hG hx).choose

theorem sourceEigenvector_toLp
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) :
    (sourceEigenvector_equation S hc h l hΓ ha hG hx).1.toLp
      (sourceEigenvector S hc h l hΓ ha hG x ell) = sourceL2Map S hc h l hΓ ha x :=
  (sourceEigenvector_spec S hc h l hΓ ha hG hx).choose_spec

theorem sourceEigenvector_ae
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) :
    (sourceL2Map S hc h l hΓ ha x : S.Point → ℂ) =ᵐ[S.area]
      sourceEigenvector S hc h l hΓ ha hG x ell := by
  rw [← sourceEigenvector_toLp S hc h l hΓ ha hG hx]
  exact (sourceEigenvector_equation S hc h l hΓ ha hG hx).1.coeFn_toLp

theorem sourceEigenvector_inner
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell)
    (hy : y ∈ eigenspace (ActualOperator.laplacian l.group hG) mu) :
    (∫ p, star (sourceEigenvector S hc h l hΓ ha hG x ell p) *
      sourceEigenvector S hc h l hΓ ha hG y mu p ∂S.area) = inner ℂ x y := by
  let M := sourceL2Map S hc h l hΓ ha
  rw [← M.inner_map_map x y]
  change _ = ∫ p, inner ℂ (M x p) (M y p) ∂S.area
  apply integral_congr_ae
  filter_upwards [sourceEigenvector_ae S hc h l hΓ ha hG hx,
    sourceEigenvector_ae S hc h l hΓ ha hG hy] with p hp hq
  dsimp only [M]
  rw [hp, hq]
  simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]

theorem sourceEigenvector_integral_zero
    (hx : x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell) (hpos : 0 < ell) :
    (∫ p, sourceEigenvector S hc h l hΓ ha hG x ell p ∂S.area) = 0 := by
  have harea : ActualPDE.surfaceArea l.group univ = S.area univ := by
    simpa only [Set.preimage_univ] using (slSource_area S hc h l hΓ ha).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (harea.symm ▸ S.finite_area)⟩
  have horth := WP.V5.Stage1.CriticalMatching.partial_eigenspaces_orthogonal
    (ActualOperator.laplacian l.group hG) (OriginalRayleigh.source_formal_adjoint l.group hG)
    0 ell (ne_of_lt hpos)
  have hzero : inner ℂ (ActualOperator.oneL2 l.group) x = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp horth) _
      (OriginalRayleigh.source_oneL2_mem_eigenspace_zero l.group hG) x hx
  let M := sourceL2Map S hc h l hΓ ha
  have h1 : (M (ActualOperator.oneL2 l.group) : S.Point → ℂ) =ᵐ[S.area] fun _ => 1 := by
    have hm : MemLp (fun _ : ActualPDE.Surface l.group => (1 : ℂ)) 2
        (ActualPDE.surfaceArea l.group) := memLp_const _
    change (sourceL2Map S hc h l hΓ ha (hm.toLp (fun _ => 1)) : S.Point → ℂ) =ᵐ[S.area] _
    rw [sourceL2Map_toLp]
    exact (sourceRepresentative_memLp S hc h l hΓ ha hm).coeFn_toLp
  rw [← M.inner_map_map] at hzero
  change (∫ p, inner ℂ (M (ActualOperator.oneL2 l.group) p) (M x p) ∂S.area) = 0 at hzero
  refine Eq.trans (integral_congr_ae ?_) hzero
  filter_upwards [h1, sourceEigenvector_ae S hc h l hΓ ha hG hx] with p hp hq
  rw [hp]
  simpa only [RCLike.inner_apply, map_one, mul_one] using hq.symm

theorem source_eigenfunction_preimage (φ : S.Point → ℂ)
    (hφ : HyperbolicL2Eigenfunction S φ ell) :
    ∃ x ∈ eigenspace (ActualOperator.laplacian l.group hG) ell,
      sourceL2Map S hc h l hΓ ha x = hφ.1.toLp φ := by
  obtain ⟨hf, hc2, hp⟩ := source_eigenfunction_actual_c2 S hc h l hΓ ha ell φ hφ
  have hs := WP.V5.Stage1.C2EigenfunctionProposal.actual_c2_eigenfunction_local_smoothness
    l.group ell _ hc2 hp
  let f := actualRepresentative S hc h l φ
  have he : ActualPDE.IsEigenSection l.group ell f := ⟨⟨hs, hf⟩, hp⟩
  refine ⟨hf.toLp f, ?_, ?_⟩
  · exact (Set.ext_iff.mp (ActualOperator.eigenspace_carrier_eq_pde l.group hG ell) _).mpr
      ⟨f, he, rfl⟩
  · rw [sourceL2Map_toLp]
    apply Lp.ext
    refine (sourceRepresentative_memLp S hc h l hΓ ha hf).coeFn_toLp.trans ?_
    rw [source_actualRepresentative]
    exact hφ.1.coeFn_toLp.symm

end WP.V5.Spectral.ActualDomination
