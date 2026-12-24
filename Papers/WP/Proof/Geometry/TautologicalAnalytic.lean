import Papers.WP.Proof.Geometry.TautologicalBundle

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal Bundle Set Topology IsManifold
open scoped Manifold ContDiff

theorem scalarTransition_analyticOn (i j : Bool) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (scalarTransition i j)
      ((tautologicalTrivialization i).baseSet∩(tautologicalTrivialization j).baseSet) := by
  cases i <;> cases j
  · exact contMDiffOn_const
  · exact (contMDiffOn_of_mem_maximalAtlas (lineChart_mem_maximalAtlas false)).mono inter_subset_left
  · exact (contMDiffOn_of_mem_maximalAtlas (lineChart_mem_maximalAtlas true)).mono inter_subset_left
  · exact contMDiffOn_const

/-- The actual tautological subbundle is a holomorphic line bundle over the
same complex projective-line atlas as the four-point family. -/
instance tautologicalAnalyticBundle : ContMDiffVectorBundle ω ℂ TautologicalFiber 𝓘(ℂ) where
  contMDiffOn_coordChangeL := by
    intro e e' he he'
    have hem : e∈range tautologicalTrivialization := he.out
    have he'm : e'∈range tautologicalTrivialization := he'.out
    obtain ⟨i,rfl⟩ := hem
    obtain ⟨j,rfl⟩ := he'm
    apply ((scalarTransition_analyticOn i j).smul
      (contMDiffOn_const : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
        (fun _ : PLine => ContinuousLinearMap.id ℂ ℂ) _)).congr
    intro p hp
    apply ContinuousLinearMap.ext
    intro c
    exact tautologicalTrivialization_coordChange i j p hp c

/-- The total space is literally the projective incidence locus with its
ambient product subspace topology. -/
def tautologicalIncidenceHomeomorph : TautologicalTotal ≃ₜ
    {q : PLine × (ℂ × ℂ) // q.2∈tautologicalLine q.1} where
  toFun p := ⟨intoAmbient p,p.snd.property⟩
  invFun q := ⟨q.val.1,⟨q.val.2,q.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := intoAmbient_continuous.subtype_mk _
  continuous_invFun := intoAmbient_isInducing.continuous_iff.mpr continuous_subtype_val

/-- Under Mathlib's explicit projectivization equivalence, these are exactly
the subspaces represented by the original projective points. -/
theorem tautologicalLine_projectivization (p : PLine) :
    (tautologicalLine p).map (LinearEquiv.finTwoArrow ℂ ℂ).symm.toLinearMap =
      (OnePoint.equivProjectivization ℂ p).submodule := by
  cases p using OnePoint.rec <;>
    simp [tautologicalLine,OnePoint.equivProjectivization_apply_infinity,
      OnePoint.equivProjectivization_apply_coe,Projectivization.submodule_mk,
      Submodule.map_span,LinearEquiv.finTwoArrow]

end WP.Geometry.ProjectiveLineBundle
