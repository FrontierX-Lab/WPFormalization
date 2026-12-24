import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Trace

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.PrimitiveTransport
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- The literal image finite cut under the COMPLETE physical class bijection. -/
def mappedFiniteCut (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    Finset (Classes.Primitive l.group) :=
  F.map (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l).toEmbedding

theorem mappedFiniteCut_card (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    (mappedFiniteCut S hc C l F).card = F.card := Finset.card_map _

theorem mappedFiniteCut_simple (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive)
    (hs : ∀ γ ∈ F, Set.InjOn (S.project ∘ (C.representative γ).axis) (Ico 0 (C.length γ))) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    ∀ c ∈ mappedFiniteCut S hc C l F,
      Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  intro c hcF
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hcF
  exact (primitiveEquiv_simple_iff S hc C l γ).mp (hs γ hγ)

theorem mappedFiniteCut_disjoint (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive)
    (hd : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint (C.trace γ) (C.trace δ)) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    ∀ c ∈ mappedFiniteCut S hc C l F, ∀ d ∈ mappedFiniteCut S hc C l F, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  intro c hcF d hdF hne
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hcF
  obtain ⟨δ, hδ, rfl⟩ := Finset.mem_map.mp hdF
  apply (primitiveEquiv_disjoint_iff S hc C l γ δ).mpr
  apply hd γ hγ δ hδ
  intro he
  exact hne (congrArg (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l) he)

theorem mappedFiniteCut_total_length (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    (∑ c ∈ mappedFiniteCut S hc C l F, Classes.length l.group c) =
      ∑ γ ∈ F, C.length γ := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  simp only [mappedFiniteCut, Finset.sum_map, Equiv.toEmbedding_apply,
    WP.V5.Stage1.CoherentLift.primitiveEquiv_length]

/-- Both finite-cut factory hypotheses refer to the SAME mapped finite set,
and its distinct classes/cardinality and physical total length agree. -/
theorem mappedFiniteCut_specs (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive)
    (hs : ∀ γ ∈ F, Set.InjOn (S.project ∘ (C.representative γ).axis) (Ico 0 (C.length γ)))
    (hd : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint (C.trace γ) (C.trace δ)) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    (∀ c ∈ mappedFiniteCut S hc C l F,
      Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c))) ∧
      (∀ c ∈ mappedFiniteCut S hc C l F, ∀ d ∈ mappedFiniteCut S hc C l F, c ≠ d →
        Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) ∧
      (mappedFiniteCut S hc C l F).card = F.card ∧
      (∑ c ∈ mappedFiniteCut S hc C l F, Classes.length l.group c) = ∑ γ ∈ F, C.length γ :=
  ⟨mappedFiniteCut_simple S hc C l F hs, mappedFiniteCut_disjoint S hc C l F hd,
    mappedFiniteCut_card S hc C l F, mappedFiniteCut_total_length S hc C l F⟩

end WP.V5.Stage1.PrimitiveTransport
