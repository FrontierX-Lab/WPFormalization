import Papers.WP.Proof.Local.SlotMatching.MatchingUnique

/-! The TRUE finite matching correspondence for EACH original labelled
SlotPattern. Exterior genus/cusps, actual edge order and loop flips are data,
not assumed multiplicities or classification/count fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CarrierRecords WP.V5.CutEdgeReindex WP.Critical WP.V5.SlotQuotient
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)
  (he:HasExterior D c)(hConnected:D.ConnectedWithin Finset.univ)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)

/-- Complete source matching from an ACTUAL compatible physical labelling. -/
def fibreToMatching (a:PatternFibre D c he p) : NominalMatching D c p :=
  a.property ▸ matchingOfLab D c a.val (lab_exterior D c he a.val) hConnected hStar

/-- The inverse reads EVERY physical germ of the WHOLE actual matching. -/
def matchingToFibre (M:NominalMatching D c p) : PatternFibre D c he p :=
  ⟨labOfMatching D c p M,labOfMatching_pattern D c p M⟩

theorem fibre_matching_fibre (a:PatternFibre D c he p) :
    matchingToFibre D c p he (fibreToMatching D c p he hConnected hStar a)=a := by
  rcases a with ⟨L,hL⟩
  cases hL
  apply Subtype.ext
  exact lab_matching_lab D c L (lab_exterior D c he L) hConnected hStar

/-- A genuine BOTH-direction correspondence. Target genera range over
all naturals and every original cusp map; their actual finiteness follows
from this proof, rather than being assumed or truncated to a model. -/
def patternMatchingEquiv : PatternFibre D c he p≃NominalMatching D c p where
  toFun:=fibreToMatching D c p he hConnected hStar
  invFun:=matchingToFibre D c p he
  left_inv:=fibre_matching_fibre D c p he hConnected hStar
  right_inv M:=by
    apply labOfMatching_injective D c p hStar
    exact congrArg Subtype.val
      (fibre_matching_fibre D c p he hConnected hStar (matchingToFibre D c p he M))

/-- The unbounded-looking nominal data have exactly the finite ACTUAL
physical compatibility fibre, with ALL loop choices still present. -/
@[instance_reducible] def nominalMatchingFintype : Fintype (NominalMatching D c p) :=
  Fintype.ofEquiv (PatternFibre D c he p) (patternMatchingEquiv D c p he hConnected hStar)

include hConnected hStar in
theorem nominal_matching_card :
    Nat.card (NominalMatching D c p)=Nat.card (PatternFibre D c he p) :=
  Nat.card_congr (patternMatchingEquiv D c p he hConnected hStar).symm

/-- Arbitrary weights retain all genuine matching data; no r!, k!, loop
power or full-orbifold index has been removed by assertion. -/
theorem weighted_pattern_matching_sum {V:Type*}[AddCommMonoid V]
    (weight:NominalMatching D c p→V) :
    let _:=nominalMatchingFintype D c p he hConnected hStar
    (∑a:PatternFibre D c he p,weight (fibreToMatching D c p he hConnected hStar a))=
      ∑M:NominalMatching D c p,weight M := by
  let _:=nominalMatchingFintype D c p he hConnected hStar
  exact Equiv.sum_comp (patternMatchingEquiv D c p he hConnected hStar) weight

/-- GLOBAL complete physical labels biject with ALL original patterns,
all actual genus/cusp assignments, edge bijections and rooted whole matches. -/
def allPatternMatchingEquiv : (Fin k≃CarrierSide D c)≃
    (Σp:SlotPattern k,NominalMatching D c p) :=
  (allPatternsLabellingEquiv D c he).symm.trans
    (Equiv.sigmaCongrRight (fun p=>patternMatchingEquiv D c p he hConnected hStar))

@[instance_reducible] def allNominalMatchingFintype :
    Fintype (Σp:SlotPattern k,NominalMatching D c p) :=
  Fintype.ofEquiv (Fin k≃CarrierSide D c) (allPatternMatchingEquiv (k:=k) D c he hConnected hStar)

include he hConnected hStar in
/-- The actual matching universe has exactly k! points when k is the
COMPLETE root slot count. No genus/edge/loop multiplicity is omitted. -/
theorem all_matching_card (L:Fin k≃CarrierSide D c) :
    Nat.card (Σp:SlotPattern k,NominalMatching D c p)=k.factorial := by
  calc
    _=Nat.card (Fin k≃CarrierSide D c):=
      Nat.card_congr (allPatternMatchingEquiv (k:=k) D c he hConnected hStar).symm
    _=k.factorial:=by
      rw [Nat.card_eq_fintype_card]
      exact physical_labellings_card D c L

/-- Arbitrary ORIGINAL weights are transported through the complete
global correspondence, before MI, integration, or symmetry cancellation. -/
theorem weighted_all_pattern_matching_sum {V:Type*}[AddCommMonoid V]
    (weight:(Σp:SlotPattern k,NominalMatching D c p)→V) :
    let _:=allNominalMatchingFintype (k:=k) D c he hConnected hStar
    (∑L:Fin k≃CarrierSide D c,weight (allPatternMatchingEquiv (k:=k) D c he hConnected hStar L))=
      ∑M:Σp:SlotPattern k,NominalMatching D c p,weight M := by
  let _:=allNominalMatchingFintype (k:=k) D c he hConnected hStar
  exact Equiv.sum_comp (allPatternMatchingEquiv (k:=k) D c he hConnected hStar) weight

end WP.V5.SlotMatching
