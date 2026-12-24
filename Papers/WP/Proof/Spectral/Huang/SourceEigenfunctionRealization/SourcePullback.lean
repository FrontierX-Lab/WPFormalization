import Papers.WP.Proof.Spectral.Huang.ActualDomination.L2Transport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace WP.V5.Spectral.SourceEigenfunctionRealization
open Set MeasureTheory Complex
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups _root_.Topology
variable (S:QuotientSurface.{u})(hc:S.domain=univ)(h:DeckRegularity S)
  (l:SL2Lift (Deck (sourceGroup S h))) [DiscreteTopology l.group]

/-- Pull back the literal source function by the already-proved SAME-cover
whole-area isometry. This is not a chosen spectral identification map. -/
def actualRepresentative (φ:S.Point→ℂ) : ActualPDE.Surface l.group→ℂ :=
  fun p=>φ (slSourceIsometry S hc h l p)

lemma actualRepresentative_project (φ:S.Point→ℂ)(z:ℍ) :
    actualRepresentative S hc h l φ (OrbitSurface.projection l.group z)=φ (S.project z) := by
  delta actualRepresentative
  rw [slSource_projection]

lemma zeroLift_actualRepresentative (φ:S.Point→ℂ)(x y:ℝ) :
    ActualPDE.zeroExtendedLift l.group (actualRepresentative S hc h l φ)
      ((x:ℂ)+(y:ℂ)*I)=hyperbolicEigenfunctionLift S φ (x,y) := by
  have hz:(x:ℂ)+(y:ℂ)*I=({re:=x,im:=y}:ℂ):=by apply Complex.ext <;> simp
  rw [hz]
  delta ActualPDE.zeroExtendedLift hyperbolicEigenfunctionLift
  by_cases hy:0<y
  · simpa only [hy,dite_true] using
      actualRepresentative_project S hc h l φ ⟨{re:=x,im:=y},hy⟩
  · simp only [hy,dite_false]

lemma source_actualRepresentative (φ:S.Point→ℂ) :
    ActualDomination.sourceRepresentative S hc h l (actualRepresentative S hc h l φ)=φ := by
  funext p
  exact congrArg φ ((slSourceIsometry S hc h l).apply_symm_apply p)

variable [IsCancelSMul l.group ℍ]
variable (hΓ:QuotientGeometrySpecification (sourceGroup S h))
  (ha:SourceAreaCompatibility S hc h hΓ)
include hΓ ha

lemma actualRepresentative_memLp {φ:S.Point→ℂ}(hφ:MemLp φ 2 S.area) :
    MemLp (actualRepresentative S hc h l φ) 2 (ActualPDE.surfaceArea l.group) :=
  hφ.comp_measurePreserving (slSource_area S hc h l hΓ ha)

lemma integral_actualRepresentative (φ:S.Point→ℂ) :
    (∫p,actualRepresentative S hc h l φ p ∂ActualPDE.surfaceArea l.group)=∫p,φ p ∂S.area := by
  exact (slSource_area S hc h l hΓ ha).integral_comp
    (slSourceIsometry S hc h l).toHomeomorph.measurableEmbedding φ

lemma integral_actualRepresentative_square (φ:S.Point→ℂ) :
    (∫p,star (actualRepresentative S hc h l φ p)*actualRepresentative S hc h l φ p
      ∂ActualPDE.surfaceArea l.group)=∫p,star (φ p)*φ p ∂S.area := by
  exact (slSource_area S hc h l hΓ ha).integral_comp
    (slSourceIsometry S hc h l).toHomeomorph.measurableEmbedding (fun p=>star (φ p)*φ p)

/-- Reverse geometric PDE dictionary, with exactly C2 regularity at this stage.
No C-infinity upgrade or closed-domain identification is assumed or asserted. -/
theorem source_eigenfunction_actual_c2 (ell:ℝ)(φ:S.Point→ℂ)
    (hφ:HyperbolicL2Eigenfunction S φ ell) :
    MemLp (actualRepresentative S hc h l φ) 2 (ActualPDE.surfaceArea l.group) ∧
    ContDiffOn ℝ (2:ℕ∞)
      (ActualPDE.zeroExtendedLift l.group (actualRepresentative S hc h l φ))
      ActualPDE.upperHalfPlaneSet ∧
    ∀z:ℍ,ActualPDE.positiveHyperbolicExpression l.group (actualRepresentative S hc h l φ) z=
      (ell:ℂ)*actualRepresentative S hc h l φ (OrbitSurface.projection l.group z) := by
  let f:=ActualPDE.zeroExtendedLift l.group (actualRepresentative S hc h l φ)
  have heq:f=(hyperbolicEigenfunctionLift S φ) ∘ Complex.equivRealProdCLM:=by
    funext z
    have hz:(z.re:ℂ)+(z.im:ℂ)*I=z:=by apply Complex.ext <;> simp
    rw [←hz]
    simpa only [f,Function.comp_def,Complex.equivRealProdCLM_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero,sub_zero]
      using zeroLift_actualRepresentative S hc h l φ z.re z.im
  have hC2on:ContDiffOn ℝ (2:ℕ∞) f ActualPDE.upperHalfPlaneSet:=by
    rw [heq]
    apply hφ.2.1.comp Complex.equivRealProdCLM.contDiff.contDiffOn
    intro z hz
    change 0<z.im at hz
    exact hz
  refine ⟨actualRepresentative_memLp S hc h l hΓ ha hφ.1,hC2on,?_⟩
  intro z
  have hz:(z.re:ℂ)+(z.im:ℂ)*I=(z:ℂ):=by apply Complex.ext <;> simp
  have hC2:ContDiffAt ℝ 2 f (z:ℂ):=hC2on.contDiffAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show (z:ℂ)∈ActualPDE.upperHalfPlaneSet from z.im_pos))
  have hLap:=ActualDomination.laplacian_eq_real_partials f z.re z.im
    (by rw [hz];exact hC2)
  have h1:(fun t:ℝ=>f ((t:ℂ)+(z.im:ℂ)*I))=
      (fun t:ℝ=>hyperbolicEigenfunctionLift S φ (t,z.im)):=by
    funext t
    exact zeroLift_actualRepresentative S hc h l φ t z.im
  have h2:(fun t:ℝ=>f ((z.re:ℂ)+(t:ℂ)*I))=
      (fun t:ℝ=>hyperbolicEigenfunctionLift S φ (z.re,t)):=by
    funext t
    exact zeroLift_actualRepresentative S hc h l φ z.re t
  rw [hz,h1,h2] at hLap
  have hp:=hφ.2.2 z.re z.im z.im_pos
  have hAt:hyperbolicEigenfunctionLift S φ (z.re,z.im)=
      actualRepresentative S hc h l φ (OrbitSurface.projection l.group z):=by
    rw [←zeroLift_actualRepresentative S hc h l φ z.re z.im,hz]
    delta ActualPDE.zeroExtendedLift
    rw [dite_eq_left (show 0<(z:ℂ).im from z.im_pos)]
  rw [hAt] at hp
  change -((z.im^2:ℝ):ℂ)*Laplacian.laplacian f (z:ℂ)=_
  rw [hLap]
  simpa only [Complex.ofReal_pow] using hp

end WP.V5.Spectral.SourceEigenfunctionRealization
