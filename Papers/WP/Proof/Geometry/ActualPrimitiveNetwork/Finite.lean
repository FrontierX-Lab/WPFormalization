import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Pairs
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

/-! True qualitative finiteness for actual primitive geodesic self crossings.
The parameter pair domain is the ORIGINAL full half-open primitive period. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]

def offDiagonalParameters (u : PrimitiveAxis (DeckGroup Γ) univ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 u.period ∧ p.2 ∈ Ico 0 u.period ∧ p.1 ≠ p.2 ∧
    OrbitSurface.projection Γ (u.axis p.1) = OrbitSurface.projection Γ (u.axis p.2)}

/-- Properness gives finitely many compact-segment translates; primitivity
and genuine line uniqueness make each translate contribute at most one
nontrivial parameter pair. This includes arbitrary nonsimple primitives. -/
theorem offDiagonalParameters_finite (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (offDiagonalParameters Γ u).Finite := by
  let K : Set ℍ := u.axis '' Icc 0 u.period
  have hK : IsCompact K := isCompact_Icc.image u.isometry.continuous
  let D : Set Γ := {g | (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}
  have hD : D.Finite := finite_disjoint_inter_image hK hK
  have hU : (⋃ g ∈ D, offDiagonalLiftPairs Γ u g).Finite :=
    hD.biUnion (fun g _ => (offDiagonalLiftPairs_subsingleton Γ u g).finite)
  apply hU.subset
  rintro p ⟨hs, ht, hne, he⟩
  obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  have hgD : g ∈ D := by
    refine ⟨u.axis p.2, ?_, p.2, ⟨ht.1, ht.2.le⟩, rfl⟩
    exact ⟨u.axis p.1, ⟨p.1, ⟨hs.1, hs.2.le⟩, rfl⟩, hg⟩
  exact mem_iUnion₂.mpr ⟨g, hgD, hs, ht, hne, hg⟩

def crossingParameters (u : PrimitiveAxis (DeckGroup Γ) univ) : Set ℝ :=
  Prod.fst '' offDiagonalParameters Γ u

theorem crossingParameters_finite (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (crossingParameters Γ u).Finite := (offDiagonalParameters_finite Γ u).image Prod.fst

omit [IsCancelSMul Γ ℍ] [DiscreteTopology Γ] in
theorem mem_crossingParameters (u : PrimitiveAxis (DeckGroup Γ) univ) (s : ℝ) :
    s ∈ crossingParameters Γ u ↔ s ∈ Ico 0 u.period ∧
      ∃ t ∈ Ico 0 u.period, s ≠ t ∧
        OrbitSurface.projection Γ (u.axis s) = OrbitSurface.projection Γ (u.axis t) := by
  constructor
  · rintro ⟨⟨s', t⟩, ⟨hs, ht, hne, he⟩, hst⟩
    cases hst
    exact ⟨hs, t, ht, hne, he⟩
  · rintro ⟨hs, t, ht, hne, he⟩
    exact ⟨(s, t), ⟨hs, ht, hne, he⟩, rfl⟩

omit [IsCancelSMul Γ ℍ] [DiscreteTopology Γ] in
/-- Away from these finitely many actual crossing parameters, every subset
of the original half-open primitive period has injective actual projection. -/
theorem projected_axis_injOn_away_crossings (u : PrimitiveAxis (DeckGroup Γ) univ)
    (J : Set ℝ) (hJ : J ⊆ Ico 0 u.period)
    (havoid : Disjoint J (crossingParameters Γ u)) :
    InjOn (OrbitSurface.projection Γ ∘ u.axis) J := by
  intro s hs t ht he
  by_contra hne
  exact Set.disjoint_left.mp havoid hs ((mem_crossingParameters Γ u s).mpr
    ⟨hJ hs, t, hJ ht, hne, he⟩)

end WP.V5.Stage1.PrimitiveNetwork
