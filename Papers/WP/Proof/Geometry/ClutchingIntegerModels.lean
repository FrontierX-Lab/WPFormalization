import Papers.WP.Proof.Geometry.ProjectiveClutchingWinding
import Papers.WP.Proof.Topology.Clutching.CircleWindingNormalization

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal WP.CircleLift Set Topology Bundle

/-- The homomorphism is the existing covering-lift winding, including the multiplication
law already proved for actual continuous circle maps. -/
def circleWindingHom : C(Circle,Circle) →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (winding (normalizedLoop f))
  map_one' := by
    change winding (normalizedLoop (ContinuousMap.const Circle 1))=0
    exact winding_normalizedLoop_const 1
  map_mul' f g := by
    change winding (normalizedLoop (f*g))=winding (normalizedLoop f)+winding (normalizedLoop g)
    exact winding_normalizedLoop_mul f g

def signedPowerBoundary (n : ℤ) : C(Circle,ℂ) :=
  ⟨fun z=>(ContinuousMap.id Circle ^ n) z,
    continuous_subtype_val.comp (ContinuousMap.id Circle ^ n).continuous⟩

theorem signedPowerBoundary_ne_zero (n : ℤ) (z : Circle) : signedPowerBoundary n z≠0 :=
  ((ContinuousMap.id Circle ^ n) z).coe_ne_zero

theorem phaseMap_signedPowerBoundary (n : ℤ) :
    phaseMap (signedPowerBoundary n) (signedPowerBoundary_ne_zero n)=ContinuousMap.id Circle ^ n := by
  apply DFunLike.ext
  intro z
  exact phase_of_circle _

theorem winding_signedPowerBoundary (n : ℤ) :
    winding (normalizedLoop (phaseMap (signedPowerBoundary n) (signedPowerBoundary_ne_zero n)))=n := by
  rw [phaseMap_signedPowerBoundary]
  have h := circleWindingHom.map_zpow (ContinuousMap.id Circle) n
  change Multiplicative.ofAdd (winding (normalizedLoop (ContinuousMap.id Circle ^ n))) =
    Multiplicative.ofAdd (winding (normalizedLoop (ContinuousMap.id Circle))) ^ n at h
  rw [winding_normalizedLoop_id] at h
  have hh := congrArg Multiplicative.toAdd h
  simpa using hh

abbrev IntegerClutchingFiber (n : ℤ) :=
  ClutchingFiber (signedPowerBoundary n) (signedPowerBoundary_ne_zero n)
abbrev IntegerClutchingTotal (n : ℤ) :=
  ClutchingTotal (signedPowerBoundary n) (signedPowerBoundary_ne_zero n)

/-- Every actual bundle in this clutching construction has an integer-power model, with
that integer computed by its original boundary loop rather than postulated as a degree. -/
theorem clutching_integer_normal_form (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :
    ∃ e : ClutchingTotal f hf ≃ₜ
        IntegerClutchingTotal (winding (normalizedLoop (phaseMap f hf))),
      ∃ Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ]
        IntegerClutchingFiber (winding (normalizedLoop (phaseMap f hf))) b,
        ∀ b v,e ⟨b,v⟩=⟨b,Φ b v⟩ :=
  exists_clutching_bundle_homeomorph_of_winding_eq f _ hf _
    (winding_signedPowerBoundary _).symm

end WP.Geometry.ComplexClutching
