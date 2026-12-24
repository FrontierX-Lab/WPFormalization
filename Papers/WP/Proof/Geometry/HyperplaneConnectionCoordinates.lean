import Papers.WP.Proof.Geometry.ProjectiveRealGeometry

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open scoped Manifold ContDiff

abbrev hyperplaneModel := ℂ →L[ℂ] ℂ

def preferredChart (p : PLine) : Bool := Classical.choose (exists_lineChart p)
lemma preferredChart_mem (p : PLine) : p∈(lineChart (preferredChart p)).source :=
  Classical.choose_spec (exists_lineChart p)

lemma preferred_hyperplane_trivialization (p : PLine) :
    trivializationAt hyperplaneModel HyperplaneFiber p=
      hyperplaneTrivialization (preferredChart p) := rfl

/-- Coordinates of an actual global section in a fixed true bundle chart. -/
def hyperplaneSectionCoefficient (i : Bool) (s : ∀ p, HyperplaneFiber p) (p : PLine) : ℂ :=
  hyperplaneChartCoefficient i ⟨p,s p⟩

lemma preferred_section_coefficient_differentiable (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ)
      (hyperplaneSectionCoefficient (preferredChart p) s) p := by
  have h := (mdifferentiableAt_section projectiveRealModel s).mp hs
  rw [preferred_hyperplane_trivialization] at h
  let L : hyperplaneModel →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).restrictScalars ℝ
  exact (L.contDiff (n:=1)).contMDiff.mdifferentiableAt one_ne_zero |>.comp p h

def realHyperplaneFiberEquiv (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    HyperplaneFiber p ≃L[ℝ] ℂ where
  toLinearEquiv := (hyperplaneFiberEquiv i p hp).toLinearEquiv.restrictScalars ℝ
  continuous_toFun := (hyperplaneFiberEquiv i p hp).continuous
  continuous_invFun := (hyperplaneFiberEquiv i p hp).symm.continuous

@[simp] lemma realHyperplaneFiberEquiv_apply (i : Bool) (p : PLine)
    (hp : p∈(lineChart i).source) (v : HyperplaneFiber p) :
    realHyperplaneFiberEquiv i p hp v=hyperplaneFiberEquiv i p hp v := rfl

lemma hyperplaneSectionCoefficient_eq (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source) :
    hyperplaneSectionCoefficient i s p=hyperplaneFiberEquiv i p hp (s p) :=
  hyperplaneChartCoefficient_eq i ⟨p,s p⟩ hp

lemma hyperplaneSectionCoefficient_add (i : Bool) (s t : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source) :
    hyperplaneSectionCoefficient i (s+t) p=
      hyperplaneSectionCoefficient i s p+hyperplaneSectionCoefficient i t p := by
  simp only [hyperplaneSectionCoefficient_eq i _ p hp,Pi.add_apply,map_add]

lemma hyperplaneSectionCoefficient_real_smul (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (g : PLine → ℝ) (p : PLine) (hp : p∈(lineChart i).source) :
    hyperplaneSectionCoefficient i (g • s) p=g p • hyperplaneSectionCoefficient i s p := by
  simp only [hyperplaneSectionCoefficient_eq i _ p hp]
  change (hyperplaneFiberEquiv i p hp) (g p • s p)=_
  let L : HyperplaneFiber p ≃L[ℝ] ℂ := realHyperplaneFiberEquiv i p hp
  exact _root_.map_smul L (g p) (s p)

lemma mvfderiv_eq_of_eventuallyEq {f g : PLine → ℂ} {p : PLine} (h : f=ᶠ[𝓝 p]g) :
    mvfderiv projectiveRealModel f p=mvfderiv projectiveRealModel g p := by
  unfold mvfderiv
  rw [h.eq_of_nhds,h.mfderiv_eq]
  rfl

lemma hyperplaneSectionCoefficient_add_deriv (i : Bool) (s t : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (hyperplaneSectionCoefficient i s) p)
    (ht : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (hyperplaneSectionCoefficient i t) p) :
    mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i (s+t)) p=
      mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i s) p+
        mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i t) p := by
  rw [←mvfderiv_add hs ht]
  apply mvfderiv_eq_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
  exact hyperplaneSectionCoefficient_add i s t q hq

lemma hyperplaneSectionCoefficient_smul_deriv (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (g : PLine → ℝ) (p : PLine) (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (hyperplaneSectionCoefficient i s) p)
    (hg : MDifferentiableAt projectiveRealModel 𝓘(ℝ) g p) :
    mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i (g • s)) p=
      g p • mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i s) p+
        (mvfderiv projectiveRealModel g p).smulRight (hyperplaneSectionCoefficient i s p) := by
  rw [←mvfderiv_smul hg hs]
  apply mvfderiv_eq_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
  exact hyperplaneSectionCoefficient_real_smul i s g q hq

end WP.Geometry.FubiniStudy
