import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.KleinIdealFrame
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalIdealAccess
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalAxesHull

/-! The ideal boundary of the actual monodromy hull is the closure of
individual, accessible original endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel Axial Axial.Classification
open WP.Topology.LineDiskCompactification WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.ClusterHulls
open WP.V5.Local.CoreCover WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull

/-- The original axial lines in any ambient frame, without adding limit
axes to the family. -/
def originalAxialLines (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K)) (x : ℍ)
    (M : SL(2, ℝ)) : Set ℍ :=
  ⋃ i : {a : componentGroup K D x // 2 < |Matrix.trace (a : SL(2, ℝ)).val|},
    range (conjugateAxis (M * conjugator i.val i.property))

private theorem originalAxialLines_isLine (P : SL(2, ℝ)) : IsLine (range (conjugateAxis P)) :=
  ⟨conjugateAxis P, isometry_conjugateAxis P, rfl⟩

/-- The line union is spanned by whole, genuine hyperbolic lines. -/
theorem originalAxialLines_isLineUnion (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K))
    (x : ℍ) (M : SL(2, ℝ)) :
    ∀ z ∈ originalAxialLines K D x M, ∃ L, IsLine L ∧ z ∈ L ∧ L ⊆ originalAxialLines K D x M := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact ⟨_, originalAxialLines_isLine _, hi, fun _ h => mem_iUnion.mpr ⟨i,h⟩⟩

/-- Its ideal boundary is the closure of the accessible endpoints read out
in the same frame. Multiplication by `I` converts Cayley coordinates to Klein. -/
theorem originalAxialLines_idealClosure (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K))
    (x : ℍ) (M : SL(2, ℝ)) :
    kleinIdealEndpoints (originalAxialLines K D x M) =
      closure ((fun w : ℂ => Complex.I * w) '' originalComponentAxialIdealEndpoints K D x M) := by
  unfold originalAxialLines
  rw [klein_ideal_ends_union_lines_eq_closure_individual _ (fun i => originalAxialLines_isLine _)]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    let P := M * conjugator i.val i.property
    rw [kleinIdealEndpoints_conjugateAxis P] at hi
    rcases hi with hz | hz
    · exact ⟨axisCurve P 0, ⟨i.val, i.property, Or.inl rfl⟩,
        (I_mul_axisCurve_zero_eq_klein_ideal P).trans hz.symm⟩
    · exact ⟨axisCurve P 1, ⟨i.val, i.property, Or.inr rfl⟩,
        (I_mul_axisCurve_one_eq_klein_ideal P).trans (Set.mem_singleton_iff.mp hz).symm⟩
  · rintro ⟨w, ⟨a, ha, he | he⟩, rfl⟩
    · refine mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
      change Complex.I * w ∈ kleinIdealEndpoints (range (conjugateAxis (M * conjugator a ha)))
      rw [he, I_mul_axisCurve_zero_eq_klein_ideal, kleinIdealEndpoints_conjugateAxis]
      exact mem_insert _ _
    · refine mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
      change Complex.I * w ∈ kleinIdealEndpoints (range (conjugateAxis (M * conjugator a ha)))
      rw [he, I_mul_axisCurve_one_eq_klein_ideal, kleinIdealEndpoints_conjugateAxis]
      exact mem_insert_of_mem _ (mem_singleton _)

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

/-- In the identity frame the original line union is exactly the axis union
of the same subgroup used in the frozen real quotient construction. -/
theorem originalAxialLines_one_eq_axialUnion (D : Set (OrbitSurface l.group)) (x : ℍ) :
    originalAxialLines l.group D x 1 = axialUnion (originalDomainPSLGroup Γ l D x) := by
  let G := originalDomainPSLGroup Γ l D x
  let L := originalDomainCoherentLift Γ l D x
  have hAxial (a : componentGroup l.group D x) :
      IsAxial (L.equivalence a : PSL2) ↔ 2 < |Matrix.trace (a : SL(2, ℝ)).val| := by
    rw [← L.projects a]
    exact isAxial_mk_iff a.val
  have hAxis (a : componentGroup l.group D x) (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|) :
      axisSet (L.equivalence a : PSL2) = range (conjugateAxis (conjugator a ha)) := by
    have he := axisSet_eq_range (L.equivalence a : PSL2) (hyperbolicAxis a ha)
      (isometry_hyperbolicAxis a ha) (translationLength a) (translationLength_pos a ha)
    apply he
    rw [← L.projects a]
    exact hyperbolicAxis_translates a ha
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨L.equivalence i.val, mem_iUnion.mpr ⟨(hAxial i.val).mpr i.property, ?_⟩⟩
    rw [hAxis i.val i.property]
    simpa only [one_mul] using hi
  · intro hz
    obtain ⟨g, hg⟩ := mem_iUnion.mp hz
    obtain ⟨ha, hz⟩ := mem_iUnion.mp hg
    let a := L.equivalence.symm g
    have he : L.equivalence a = g := L.equivalence.apply_symm_apply g
    have hax := (hAxial a).mp (by rwa [he])
    refine mem_iUnion.mpr ⟨⟨a, hax⟩, ?_⟩
    rw [← he, hAxis a hax] at hz
    simpa only [one_mul] using hz

/-- Framing a line union is actual pointwise action on all its original axes. -/
theorem originalAxialLines_frame_eq_image (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K))
    (x : ℍ) (M : SL(2, ℝ)) :
    originalAxialLines K D x M = (fun p : ℍ => M • p) '' originalAxialLines K D x 1 := by
  unfold originalAxialLines
  rw [image_iUnion]
  congr 1
  funext i
  rw [one_mul]
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨conjugateAxis (conjugator i.val i.property) t, mem_range_self t,
      by simp only [conjugateAxis,mul_smul]⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t, by simp only [conjugateAxis,mul_smul]⟩

end WP.V5.Spectral.Classical
