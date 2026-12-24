import Papers.WP.Proof.Geometry.ProjectiveClutchingCoordinates
import Papers.WP.Proof.Geometry.AnalyticScalarBundleAssembly

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal WP.CircleLift Set Topology Bundle AnalyticBundleGluing
open scoped Manifold ContDiff

variable (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0)
  (a : Bool → PLine → ℂ) (hne : ∀ i b,b∈(lineChart i).source → a i b≠0)

def clutchingLocalEquiv (i : Bool) (b : PLine) (hb : b∈(lineChart i).source) :
    ClutchingFiber f hf b ≃L[ℂ] ClutchingFiber g hg b :=
  scaledFiberEquiv (clutchingTrivialization f hf i) (clutchingTrivialization g hg i)
    (lineChart i).source (fun _ h=>h) (fun _ h=>h) (a i) (hne i) b hb

theorem clutchingLocalEquiv_apply (i : Bool) (b : PLine)
    (hb : b∈(lineChart i).source) (v : ClutchingFiber f hf b) :
    clutchingLocalEquiv f g hf hg a hne i b hb v =
      (coordScalar (radialClutchingScalar g) i (clutchingIndex b) b * a i b *
        coordScalar (radialClutchingScalar f) (clutchingIndex b) i b) • v := by
  change (clutchingCoordinate g hg i b hb).symm
    (a i b • clutchingCoordinate f hf i b hb v) = _
  rw [clutchingCoordinate_symm,clutchingCoordinate_apply]
  let w : ClutchingModel := v
  change coordScalar (radialClutchingScalar g) i (clutchingIndex b) b •
    (a i b • (coordScalar (radialClutchingScalar f) (clutchingIndex b) i b • w)) =
      (coordScalar (radialClutchingScalar g) i (clutchingIndex b) b * a i b *
        coordScalar (radialClutchingScalar f) (clutchingIndex b) i b) • w
  simp only [smul_smul,mul_assoc]

theorem clutchingLocalEquiv_compatible
    (hcross : ∀ b,b∈projectiveClutchingOverlap →
      a false b * radialClutchingScalar f b = a true b * radialClutchingScalar g b)
    (i j : Bool) (b : PLine) (hi : b∈(lineChart i).source) (hj : b∈(lineChart j).source) :
    clutchingLocalEquiv f g hf hg a hne i b hi =
      clutchingLocalEquiv f g hf hg a hne j b hj := by
  by_cases hij : i=j
  · subst j; rfl
  have hb : b∈projectiveClutchingOverlap := by
    cases i <;> cases j <;> simp_all [projectiveClutchingOverlap]
  have hfn := radialClutchingScalar_ne_zero f hf b hb
  have hgn := radialClutchingScalar_ne_zero g hg b hb
  have hh := hcross b hb
  ext v
  rw [clutchingLocalEquiv_apply,clutchingLocalEquiv_apply]
  apply congrArg (fun c : ℂ => c • v)
  cases i <;> cases j <;> cases he : clutchingIndex b <;>
    simp only [coordScalar,he,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,ite_false,ite_true,
      mul_one,one_mul] at *
  all_goals first | contradiction | field_simp [hfn,hgn]
  all_goals first | linear_combination hh | linear_combination -hh

variable (hcont : ∀ i,ContinuousOn (a i) (lineChart i).source)
  (hcross : ∀ b,b∈projectiveClutchingOverlap →
    a false b * radialClutchingScalar f b = a true b * radialClutchingScalar g b)

/-- A continuous complex-linear bundle isomorphism on the two original core topologies. -/
def clutchingGaugeHomeomorph : ClutchingTotal f hf ≃ₜ ClutchingTotal g hg :=
  scalarAtlasHomeomorph (n:=0) 𝓘(ℂ)
    (fun i=>(lineChart i).source) exists_lineChart (fun i=>(lineChart i).open_source)
    (clutchingTrivialization f hf) (clutchingTrivialization g hg)
    (fun _ _ h=>h) (fun _ _ h=>h) a hne
    (fun i=>contMDiffOn_zero_iff.mpr (hcont i))
    (clutchingLocalEquiv_compatible f g hf hg a hne hcross)

def clutchingGaugeFiberEquiv (b : PLine) :
    ClutchingFiber f hf b ≃L[ℂ] ClutchingFiber g hg b :=
  scalarAtlasFiberEquiv (fun i=>(lineChart i).source) exists_lineChart
    (clutchingTrivialization f hf) (clutchingTrivialization g hg)
    (fun _ _ h=>h) (fun _ _ h=>h) a hne b

theorem clutchingGaugeHomeomorph_fiber (b : PLine) (v : ClutchingFiber f hf b) :
    clutchingGaugeHomeomorph f g hf hg a hne hcont hcross ⟨b,v⟩ =
      ⟨b,clutchingGaugeFiberEquiv f g hf hg a hne b v⟩ := rfl

theorem clutchingGaugeHomeomorph_proj (p : ClutchingTotal f hf) :
    (clutchingGaugeHomeomorph f g hf hg a hne hcont hcross p).proj = p.proj := rfl

end WP.Geometry.ComplexClutching
