import Papers.WP.Proof.Spectral.Huang.ActualDomination.ComplexCoordinates
import Papers.WP.Proof.Spectral.Huang.Detector.HuangSpectralRealization
import Papers.WP.Proof.Spectral.Joint.SourceLiftCompatibility
import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory Complex
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups Topology
variable (S:QuotientSurface.{u})(hc:S.domain=univ)(h:DeckRegularity S)
  (l:SL2Lift (Deck (sourceGroup S h))) [DiscreteTopology l.group]

def sourceRepresentative (f:ActualPDE.Surface l.group→ℂ) : S.Point→ℂ :=
  fun p=>f ((slSourceIsometry S hc h l).symm p)

lemma sourceRepresentative_project (f:ActualPDE.Surface l.group→ℂ)(z:ℍ) :
    sourceRepresentative S hc h l f (S.project z)=f (OrbitSurface.projection l.group z) := by
  delta sourceRepresentative
  rw [←slSource_projection S hc h l z]
  rw [IsometryEquiv.symm_apply_apply]

/-- The source real-two-coordinate and actual complex zero extensions are the
SAME upstairs function, including the irrelevant lower half-plane extension. -/
lemma hyperbolicLift_sourceRepresentative (f:ActualPDE.Surface l.group→ℂ)(x y:ℝ) :
    hyperbolicEigenfunctionLift S (sourceRepresentative S hc h l f) (x,y)=
      ActualPDE.zeroExtendedLift l.group f ((x:ℂ)+(y:ℂ)*I) := by
  have hz:(x:ℂ)+(y:ℂ)*I=({re:=x,im:=y}:ℂ):=by apply Complex.ext <;> simp
  rw [hz]
  delta hyperbolicEigenfunctionLift ActualPDE.zeroExtendedLift
  by_cases hy:0<y
  · simpa only [hy,dite_true]
      using sourceRepresentative_project S hc h l f ⟨{re:=x,im:=y},hy⟩
  · simp only [hy,dite_false]

variable [IsCancelSMul l.group ℍ]

lemma sourceRepresentative_memLp
    (hΓ:QuotientGeometrySpecification (sourceGroup S h))
    (ha:SourceAreaCompatibility S hc h hΓ)
    {f:ActualPDE.Surface l.group→ℂ}(hf:MemLp f 2 (ActualPDE.surfaceArea l.group)) :
    MemLp (sourceRepresentative S hc h l f) 2 S.area := by
  let e:OrbitSurface l.group ≃ᵐ S.Point:=(slSourceIsometry S hc h l).toHomeomorph.toMeasurableEquiv
  have he:MeasurePreserving e (ActualPDE.surfaceArea l.group) S.area:=
    slSource_area S hc h l hΓ ha
  exact hf.comp_measurePreserving (MeasurePreserving.symm e he)

/-- Only the needed one-way classical-object dictionary. A genuine smooth
actual eigensection becomes the C2 source PDE eigensection used by RH. All
coordinates and measures are transported by the already-proved same-cover,
whole-area isometry; no new analytic or statistical input is introduced. -/
theorem actual_eigensection_source_pde
    (hΓ:QuotientGeometrySpecification (sourceGroup S h))
    (ha:SourceAreaCompatibility S hc h hΓ)
    (ell:ℝ)(f:ActualPDE.Surface l.group→ℂ)(hf:ActualPDE.IsEigenSection l.group ell f) :
    HyperbolicL2Eigenfunction S (sourceRepresentative S hc h l f) ell := by
  refine ⟨sourceRepresentative_memLp S hc h l hΓ ha hf.1.2,?_,?_⟩
  · have hEq:hyperbolicEigenfunctionLift S (sourceRepresentative S hc h l f)=
        (ActualPDE.zeroExtendedLift l.group f) ∘ Complex.equivRealProdCLM.symm:=by
      funext p
      simpa only [Function.comp_def,Complex.equivRealProdCLM_symm_apply]
        using hyperbolicLift_sourceRepresentative S hc h l f p.1 p.2
    rw [hEq]
    have hC2:ContDiffOn ℝ (2:ℕ∞) (ActualPDE.zeroExtendedLift l.group f) ActualPDE.upperHalfPlaneSet:=
      hf.1.1.of_le (by simp)
    apply hC2.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn
    intro p hp
    change (0:ℝ)<p.2 at hp
    change (0:ℝ)<(Complex.equivRealProdCLM.symm p).im
    simpa only [Complex.equivRealProdCLM_symm_apply,
      Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,zero_add,add_zero] using hp
  · intro x y hy
    have h1:(fun t:ℝ=>hyperbolicEigenfunctionLift S (sourceRepresentative S hc h l f) (t,y))=
        (fun t:ℝ=>ActualPDE.zeroExtendedLift l.group f ((t:ℂ)+(y:ℂ)*I)):=by
      funext t
      exact hyperbolicLift_sourceRepresentative S hc h l f t y
    have h2:(fun t:ℝ=>hyperbolicEigenfunctionLift S (sourceRepresentative S hc h l f) (x,t))=
        (fun t:ℝ=>ActualPDE.zeroExtendedLift l.group f ((x:ℂ)+(t:ℂ)*I)):=by
      funext t
      exact hyperbolicLift_sourceRepresentative S hc h l f x t
    rw [h1,h2,hyperbolicLift_sourceRepresentative S hc h l f x y]
    let z:ℍ:=⟨(x:ℂ)+(y:ℂ)*I,by simpa using hy⟩
    have hz:z.im=y:=by dsimp only [z];simp
    have hC2:ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift l.group f) (z:ℂ):=
      (hf.1.1.of_le (by simp)).contDiffAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)
    have hLap:=laplacian_eq_real_partials (ActualPDE.zeroExtendedLift l.group f) x y hC2
    have hp:=hf.2 z
    change -((z.im^2:ℝ):ℂ)*Laplacian.laplacian (ActualPDE.zeroExtendedLift l.group f) (z:ℂ)=
      (ell:ℂ)*f (OrbitSurface.projection l.group z) at hp
    rw [hz] at hp
    change -((y^2:ℝ):ℂ)*Laplacian.laplacian (ActualPDE.zeroExtendedLift l.group f)
      ((x:ℂ)+(y:ℂ)*I)=(ell:ℂ)*f (OrbitSurface.projection l.group z) at hp
    rw [hLap] at hp
    have hAt:ActualPDE.zeroExtendedLift l.group f ((x:ℂ)+(y:ℂ)*I)=
        f (OrbitSurface.projection l.group z):=by
      delta ActualPDE.zeroExtendedLift
      rw [dite_eq_left (show (0:ℝ)<((x:ℂ)+(y:ℂ)*I).im by simpa using hy)]
    rw [hAt]
    simpa only [Complex.ofReal_pow] using hp

end WP.V5.Spectral.ActualDomination
