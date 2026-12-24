import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Lines
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.ActualFiniteGeodesicCutLifts

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.FinitePrimitive
open Set WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking
variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]

def intersectionParameters (u v : PrimitiveAxis (DeckGroup Γ) univ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 v.period ∧ p.2 ∈ Ico 0 u.period ∧
    OrbitSurface.projection Γ (v.axis p.1) = OrbitSurface.projection Γ (u.axis p.2)}

/-- Every pair of DISTINCT primitive classes has finitely many original
full-period intersection parameter pairs, with no simplicity assumption. -/
theorem intersectionParameters_finite (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hne : Classes.classOf Γ u ≠ Classes.classOf Γ v) :
    (intersectionParameters Γ u v).Finite := by
  let K : Set ℍ := u.axis '' Icc 0 u.period
  let J : Set ℍ := v.axis '' Icc 0 v.period
  have hK : IsCompact K := isCompact_Icc.image u.isometry.continuous
  have hJ : IsCompact J := isCompact_Icc.image v.isometry.continuous
  let D : Set Γ := {g | (((fun z : ℍ => g • z) '' J) ∩ K).Nonempty}
  have hD : D.Finite := finite_disjoint_inter_image hJ hK
  have hU : (⋃ g ∈ D, liftPairs Γ u v g).Finite :=
    hD.biUnion (fun g _ => (liftPairs_subsingleton Γ u v hne g).finite)
  apply hU.subset
  rintro p ⟨hs, ht, he⟩
  obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  have hgD : g ∈ D := by
    refine ⟨u.axis p.2, ?_, p.2, ⟨ht.1, ht.2.le⟩, rfl⟩
    exact ⟨v.axis p.1, ⟨p.1, ⟨hs.1, hs.2.le⟩, rfl⟩, hg⟩
  exact mem_iUnion₂.mpr ⟨g, hgD, hs, ht, hg⟩

/-- The original projected trace determines its unoriented primitive class. -/
theorem primitive_trace_injective : Function.Injective (Classes.trace Γ) := by
  intro c d hTrace
  by_contra hNe
  let u := Classes.representative Γ c
  let v := Classes.representative Γ d
  have hClass : Classes.classOf Γ u ≠ Classes.classOf Γ v := by
    simpa only [u,v,Classes.class_representative] using hNe
  have hFinite := intersectionParameters_finite Γ u v hClass
  have hCover : Ico 0 v.period ⊆ Prod.fst '' intersectionParameters Γ u v := by
    intro t ht
    have hy : OrbitSurface.projection Γ (v.axis t) ∈ Classes.trace Γ d :=
      ⟨v.axis t,mem_range_self t,rfl⟩
    rw [← hTrace] at hy
    obtain ⟨_,⟨s,rfl⟩,hs⟩ := hy
    obtain ⟨r,γ,hr,hEquiv⟩ := FiniteCut.axis_period_reduction Γ c s
    have he : OrbitSurface.projection Γ (v.axis t) = OrbitSurface.projection Γ (u.axis r) := by
      rw [← hs,hEquiv,OrbitSurface.projection_smul]
    exact ⟨(t,r),⟨ht,hr,he⟩,rfl⟩
  exact (Set.Ico_infinite v.period_pos).not_finite ((hFinite.image Prod.fst).subset hCover)

end WP.V5.Stage1.FinitePrimitive
