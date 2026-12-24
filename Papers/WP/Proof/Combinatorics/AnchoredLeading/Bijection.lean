import Papers.WP.Proof.Combinatorics.AnchoredLeading.Uniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.AnchoredLeading
open WP.External WP.Critical

/-- ALL original individually labelled cusp maps yielding stable actual cut
components, with no fabricated zero value for unstable geometric volumes. -/
def stableAssignments {r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ) (n : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter (fun sigma => ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)

def stableAllocation (o : AnchoredOrbits T S a (g:=g) (n:=n)) : stableAssignments S a n :=
  ⟨anchoredCusps T S a o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,anchoredCusps_stable T S a o⟩⟩

lemma stableAllocation_injective : Function.Injective (stableAllocation T S a (g:=g) (n:=n)) := by
  intro o p he
  exact anchoredCusps_injective T S a (congrArg Subtype.val he)

/-- Every stable original cusp map is ACTUALLY realized by a class of T,
using its normal cut-realization theorem. Unique-root rigidity proves that
the chosen anchored realization recovers exactly those original labels. -/
theorem stableAllocation_surjective (hS : S.Connected) (root : Fin q) (m : ℕ)
    (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    (hEuler : (∑ i, a i)+r+1=g+q) : Function.Surjective (stableAllocation T S a (g:=g) (n:=n)) := by
  intro sigma
  have hs := (Finset.mem_filter.mp sigma.property).2
  have hc : (S.cutData a sigma.val).ConnectedWithin Finset.univ := hS
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes (g:=g) (S.cutData a sigma.val) hs hc hEuler
  let R : S.Realization (T.cut o) := realizationOfIsomorphism S a sigma.val I.symm
  have hR : R.genus=a := realizationOfIsomorphism_genus S a sigma.val I.symm
  let O : AnchoredOrbits T S a (g:=g) (n:=n) := ⟨o,⟨R,hR⟩⟩
  refine ⟨O,Subtype.ext ?_⟩
  exact (anchoredCusps_eq_of_realization T S hS a root hm hroot hz O R hR).trans
    (realizationOfIsomorphism_cusps S a sigma.val I.symm)

/-- A TRUE bijection between actual original genus-anchored classes and
stable original labelled cusp assignments, with all source Euler/stability
conditions retained and no bijection or cardinality as a premise. -/
def stableAssignmentEquiv (hS : S.Connected) (root : Fin q) (m : ℕ)
    (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    (hEuler : (∑ i, a i)+r+1=g+q) : AnchoredOrbits T S a (g:=g) (n:=n) ≃ stableAssignments S a n :=
  Equiv.ofBijective (stableAllocation T S a)
    ⟨stableAllocation_injective T S a,stableAllocation_surjective T S a hS root m hm hroot hz hEuler⟩

end WP.V5.Stage1.AnchoredLeading
