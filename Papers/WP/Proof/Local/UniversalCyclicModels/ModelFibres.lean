import Papers.WP.Proof.Local.UniversalCyclicModels.SurfaceModels
import Papers.WP.Proof.Local.CyclicTupleUnfolding.WholeSigned

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CarrierIntegrability
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Stage1.CyclicUnfold
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The actual unnormalized frame integral on the complete standard cusp.
The primitive tuple statistic itself keeps both generator signs. -/
def parabolicNNFibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ fr,quotientTupleSum parabolicModel R j univ (univ_tuple_invariant _ j) f fr ∂frameMeasure parabolicModel

def hyperbolicNNFibre (L : ℝ) (hL : 0<L) (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ fr,quotientTupleSum (hyperbolicModel L hL) R j univ (univ_tuple_invariant _ j) f fr
    ∂frameMeasure (hyperbolicModel L hL)

def parabolicSignedFibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) : ℝ :=
  ∫ fr,signedQuotientTupleSum parabolicModel R j univ (univ_tuple_invariant _ j) f fr ∂frameMeasure parabolicModel

def hyperbolicSignedFibre (L : ℝ) (hL : 0<L) (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) : ℝ :=
  ∫ fr,signedQuotientTupleSum (hyperbolicModel L hL) R j univ (univ_tuple_invariant _ j) f fr
    ∂frameMeasure (hyperbolicModel L hL)

lemma parabolic_cover_conjugacy (Gamma : SurfaceGroup) (c : Deck Gamma) (hc : (c:PSL2)≠1)
    (hpar : ∃ A : SL(2,ℝ),projectSL A=(c:PSL2) ∧ |Matrix.trace A.val|=2) :
    ∃ C : PSL2,(subgroupSurface Gamma (Subgroup.zpowers c)).val.group.map
      (MulAut.conj C).toMonoidHom=parabolicModel.val.group := by
  obtain ⟨C,hC|hC⟩:=parabolic_normal_form (c:PSL2) hc hpar
  · refine ⟨C,?_⟩
    rw [subgroup_cyclic_group,MonoidHom.map_zpowers,parabolicModel_group]
    change Subgroup.zpowers (C*(c:PSL2)*C⁻¹)=_
    rw [hC]
  · refine ⟨C,?_⟩
    rw [subgroup_cyclic_group,MonoidHom.map_zpowers,parabolicModel_group]
    change Subgroup.zpowers (C*(c:PSL2)*C⁻¹)=_
    rw [hC,Subgroup.zpowers_inv]

lemma hyperbolic_cover_conjugacy (Gamma : SurfaceGroup) (r : PSLAxis Gamma) :
    ∃ C : PSL2,(subgroupSurface Gamma (Subgroup.zpowers r.deck)).val.group.map
      (MulAut.conj C).toMonoidHom=(hyperbolicModel r.period r.period_pos).val.group := by
  obtain ⟨C,hC⟩:=axial_period_normal_form (r.deck:PSL2) r.axis r.isometry r.period r.period_pos r.translates
  refine ⟨C,?_⟩
  rw [subgroup_cyclic_group,MonoidHom.map_zpowers,hyperbolicModel_group]
  change Subgroup.zpowers (C*(r.deck:PSL2)*C⁻¹)=_
  rw [hC]

/-- Actual cusp-cover fibre = one universal standard-cusp fibre. No area
normalization, class-function condition or extra factor2 is inserted. -/
theorem parabolic_cover_NNFibre (Gamma : SurfaceGroup) (c : Deck Gamma) (hc : (c:PSL2)≠1)
    (hpar : ∃ A : SL(2,ℝ),projectSL A=(c:PSL2) ∧ |Matrix.trace A.val|=2)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr,quotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
      (univ_tuple_invariant _ j) f fr ∂frameMeasure (subgroupSurface Gamma (Subgroup.zpowers c)))=
      parabolicNNFibre R j f := by
  obtain ⟨C,hC⟩:=parabolic_cover_conjugacy Gamma c hc hpar
  exact univ_frame_lintegral_conjugacy _ _ C hC R j f hf

theorem hyperbolic_cover_NNFibre (Gamma : SurfaceGroup) (r : PSLAxis Gamma)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr,quotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers r.deck)) R j univ
      (univ_tuple_invariant _ j) f fr ∂frameMeasure (subgroupSurface Gamma (Subgroup.zpowers r.deck)))=
      hyperbolicNNFibre r.period r.period_pos R j f := by
  obtain ⟨C,hC⟩:=hyperbolic_cover_conjugacy Gamma r
  exact univ_frame_lintegral_conjugacy _ _ C hC R j f hf

theorem parabolic_cover_signedFibre (Gamma : SurfaceGroup) (c : Deck Gamma) (hc : (c:PSL2)≠1)
    (hpar : ∃ A : SL(2,ℝ),projectSL A=(c:PSL2) ∧ |Matrix.trace A.val|=2)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) :
    cyclicSignedFrameFibre Gamma c R j f=parabolicSignedFibre R j f := by
  obtain ⟨C,hC⟩:=parabolic_cover_conjugacy Gamma c hc hpar
  exact univ_frame_signed_integral_conjugacy _ _ C hC R j f hf

theorem hyperbolic_cover_signedFibre (Gamma : SurfaceGroup) (r : PSLAxis Gamma)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) :
    cyclicSignedFrameFibre Gamma r.deck R j f=hyperbolicSignedFibre r.period r.period_pos R j f := by
  obtain ⟨C,hC⟩:=hyperbolic_cover_conjugacy Gamma r
  exact univ_frame_signed_integral_conjugacy _ _ C hC R j f hf

end WP.V5.Stage1.CyclicModels
