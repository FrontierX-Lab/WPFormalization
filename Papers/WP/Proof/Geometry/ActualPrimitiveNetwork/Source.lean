import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Finite
import Papers.WP.Proof.Geometry.CoherentSL.Primitive

/-! Literal transfer to the original complete source catalogue. No change
of representative, period, parameter, point, length or curve class occurs. -/
noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.HyperbolicPacking

variable (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)

def sourceOffDiagonalParameters (γ : C.Primitive) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 (C.length γ) ∧ p.2 ∈ Ico 0 (C.length γ) ∧ p.1 ≠ p.2 ∧
    S.project ((C.representative γ).axis p.1) = S.project ((C.representative γ).axis p.2)}

/-- Every actual original primitive curve has finitely many nontrivial
self-intersection parameter pairs in its literal primitive period. A GIVEN
coherent lift is used only as a truthful equivalence of the same action. -/
theorem sourceOffDiagonalParameters_finite (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) (γ : C.Primitive) :
    (sourceOffDiagonalParameters S C γ).Finite := by
  let : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
  let : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
  let a := CoherentLift.axisToSL S l (C.representative γ)
  apply (offDiagonalParameters_finite l.group a).subset
  rintro p ⟨hs, ht, hne, he⟩
  refine ⟨hs, ht, hne, ?_⟩
  apply (CoherentLift.sourceIsometry S hc l).injective
  simpa only [CoherentLift.sourceIsometry_projection, a, CoherentLift.axisToSL] using he

def sourceCrossingParameters (γ : C.Primitive) : Set ℝ :=
  Prod.fst '' sourceOffDiagonalParameters S C γ

theorem sourceCrossingParameters_finite (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) (γ : C.Primitive) :
    (sourceCrossingParameters S C γ).Finite :=
  (sourceOffDiagonalParameters_finite S C hc l γ).image Prod.fst

theorem mem_sourceCrossingParameters (γ : C.Primitive) (s : ℝ) :
    s ∈ sourceCrossingParameters S C γ ↔ s ∈ Ico 0 (C.length γ) ∧
      ∃ t ∈ Ico 0 (C.length γ), s ≠ t ∧
        S.project ((C.representative γ).axis s) = S.project ((C.representative γ).axis t) := by
  constructor
  · rintro ⟨⟨s', t⟩, ⟨hs, ht, hne, he⟩, hst⟩
    cases hst
    exact ⟨hs, t, ht, hne, he⟩
  · rintro ⟨hs, t, ht, hne, he⟩
    exact ⟨(s, t), ⟨hs, ht, hne, he⟩, rfl⟩

/-- The actual original parametrization is injective on any period subset
avoiding its actual crossing parameters. No auxiliary simple curve is chosen. -/
theorem source_projected_axis_injOn_away_crossings (γ : C.Primitive)
    (J : Set ℝ) (hJ : J ⊆ Ico 0 (C.length γ))
    (havoid : Disjoint J (sourceCrossingParameters S C γ)) :
    InjOn (S.project ∘ (C.representative γ).axis) J := by
  intro s hs t ht he
  by_contra hne
  exact Set.disjoint_left.mp havoid hs ((mem_sourceCrossingParameters S C γ s).mpr
    ⟨hJ hs, t, hJ ht, hne, he⟩)

end WP.V5.Stage1.PrimitiveNetwork
