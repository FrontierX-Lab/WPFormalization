import Papers.WP.Proof.Combinatorics.ProfileNonleading.Counts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v wv z
namespace WP.V5.Stage1.ProfileNonleading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfileAggregate
variable {r q : ℕ}

/-- Source leading pattern expressed directly on the ORIGINAL genus vector
and incidence, independent of any chosen exterior profile enumeration. -/
def OriginalLeading (S : CutSkeleton r q) (U : Finset (Fin q)) (h a : Fin q → ℕ) : Prop :=
  (∑ i∈U, h i)=0 ∧ (twoCaps S U a).card=0 ∧ (stableOutside S U a).card=1 ∧
    (S.emptyCuspData.internalEdges U).card=0 ∧ carrierSlots S.emptyCuspData U=(oneCaps S U a).card+U.card

/-- Every valid source representation of the same ORIGINAL genus vector
has the same leading/nonleading status. Count invariance is proved above;
there is no invariance or classification result supplied as a premise. -/
theorem leading_iff_original (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h a : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) (hp : ProfileIndex.Valid S U p)
    (N : ℕ) (hA : outsideGenus U a∈actualProfileAllocations S U p.order N) :
    Leading S U h p↔OriginalLeading S U h a := by
  obtain ⟨h1,h2,hs⟩ := profile_counts_match S hS U hU a p hp N hA
  unfold Leading OriginalLeading
  rw [h1,h2,hs]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,wv} G} (T : MulticurveTopology.{u,v,wv,z} G H)
  {g n : ℕ} (S : CutSkeleton r q)

def nonleadingOrbits (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)) :=
  (rootFixedOrbits T S F U h d).filter (fun o => ¬OriginalLeading S U h (CutGraphOrbits.allocation T S o).1)

lemma rootFixed_nonleadingOrbits (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) :
    rootFixedOrbits T S (nonleadingOrbits T S F U h d) U h d=nonleadingOrbits T S F U h d := by
  ext o
  constructor
  · intro ho
    exact (Finset.mem_filter.mp ho).1
  · intro ho
    have hrc := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2
    exact Finset.mem_filter.mpr ⟨ho,hrc⟩

/-- A genuinely nonleading ORIGINAL orbit cannot enter a leading profile
under another exterior enumeration. The assertion follows from actual counts,
not from an additional class-exclusion or source result field. -/
theorem leading_profile_empty_on_nonleading (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) (hp : ProfileIndex.Valid S U p)
    (hL : Leading S U h p) : indexedProfileOrbits T S (nonleadingOrbits T S F U h d) U h d p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  obtain ⟨hoN,_hr,_hc,hA⟩ := Finset.mem_filter.mp ho
  have hnot := (Finset.mem_filter.mp hoN).2
  exact hnot ((leading_iff_original S hS U hU h (CutGraphOrbits.allocation T S o).1 p hp _ hA).mp hL)

end WP.V5.Stage1.ProfileNonleading
