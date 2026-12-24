import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.BasedWindow

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical UpperHalfPlane BigOperators
universe u v
namespace WP.V5.Stage1.IntersectingPairs
open Set WP.External.HyperbolicPacking WP.Critical.PrimitivePacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral

/-- Actual complete primitive class neighbours, not a freely chosen list. -/
abbrev Neighbor {S : QuotientSurface.{u}} (C : PrimitiveGeometry.{u,v} S)
    (γ : C.Primitive) (L : ℝ) :=
  {δ : C.Primitive // C.length δ≤L ∧ ¬Disjoint (C.trace γ) (C.trace δ)}

instance neighborFinite {S : QuotientSurface.{u}} (C : PrimitiveGeometry.{u,v} S)
    (γ : C.Primitive) (L : ℝ) : Finite (Neighbor C γ L) :=
  Finite.of_injective
    (fun δ : Neighbor C γ L => (⟨δ.val,(C.mem_short L δ.val).mpr δ.property.1⟩ : {δ // δ∈C.short L}))
    (by intro a b he;exact Subtype.ext (congrArg (fun z : {δ // δ∈C.short L} => z.val) he))

/-- Source appN412: a uniform finite number of bounded-length primitive
geodesics meet ANY fixed bounded-length geodesic. The complete actual
catalogue maps injectively into the finite grid of true W.1 primitive windows. -/
theorem uniform_intersecting_neighbours (L : ℝ) (hL : 0≤L) :
    ∃K : ℕ,∀(S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S),
      S.domain=univ → ∀_reg : DeckRegularity S,∀γ : C.Primitive,C.length γ≤L →
        Nat.card (Neighbor C γ L)≤K := by
  obtain ⟨M,hM⟩ := UniformPrimitiveProof.uniform_primitive_card_bound (L+2) (by linarith)
  refine ⟨(Nat.ceil L+1)*M,?_⟩
  intro S C hc reg γ hγ
  let p (i : Fin (Nat.ceil L+1)) := S.project ((C.representative γ).axis (i.val : ℝ))
  let W (i : Fin (Nat.ceil L+1)) :=
    primitiveWindow (frameDeck (sourceGroup S reg) (pointFrame S (p i))) (L+2)
  have hW (i : Fin (Nat.ceil L+1)) : (W i).Finite ∧ (W i).ncard≤M :=
    hM _ (frameDeck_discrete (sourceGroup S reg) (pointFrame S (p i))) (frameDeck_torsionFree _ _)
  have (i : Fin (Nat.ceil L+1)) : Finite (W i) := (hW i).1.to_subtype
  let (i : Fin (Nat.ceil L+1)) : Fintype (W i) := Fintype.ofFinite (W i)
  let : Fintype (Neighbor C γ L) := Fintype.ofFinite (Neighbor C γ L)
  have hrep (δ : Neighbor C γ L) :
      ∃i : Fin (Nat.ceil L+1),∃η : S.Γ,
        BasedRep C δ.val η ∧ wordCode S (p i) η∈W i := by
    obtain ⟨i,q,hq,hclose⟩ := intersect_grid C hc L γ δ.val hγ δ.property.2
    obtain ⟨η,hη,hmove⟩ := exists_basedRep_close C δ.val (p i) 1 ⟨q,hq,hclose⟩
    refine ⟨i,η,hη,wordCode_mem_window reg C δ.val (p i) η hη (L+2) ?_⟩
    exact hmove.le.trans (by linarith [δ.property.1])
  choose i η hη hmem using hrep
  let enc (δ : Neighbor C γ L) : Σj : Fin (Nat.ceil L+1),W j :=
    ⟨i δ,⟨wordCode S (p (i δ)) (η δ),hmem δ⟩⟩
  have henc : Function.Injective enc := by
    intro a b he
    have hi : i a=i b := congrArg Sigma.fst he
    have hw := congrArg (fun q : Σj : Fin (Nat.ceil L+1),W j => q.2.val) he
    change wordCode S (p (i a)) (η a)=wordCode S (p (i b)) (η b) at hw
    rw [hi] at hw
    have hηeq := wordCode_injective S (p (i b)) hw
    apply Subtype.ext
    exact primitive_eq_of_basedRep C (hηeq ▸ hη a) (hη b)
  calc
    _ = Fintype.card (Neighbor C γ L) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Σj : Fin (Nat.ceil L+1),W j) := Fintype.card_le_of_injective enc henc
    _ = ∑j : Fin (Nat.ceil L+1),Fintype.card (W j) := Fintype.card_sigma
    _ ≤ ∑_j : Fin (Nat.ceil L+1),M := Finset.sum_le_sum (fun j _ => by
      rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (hW j).2)
    _ = (Nat.ceil L+1)*M := by simp

end WP.V5.Stage1.IntersectingPairs
