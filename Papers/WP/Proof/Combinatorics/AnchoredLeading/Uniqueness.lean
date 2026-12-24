import Papers.WP.Proof.Combinatorics.AnchoredLeading.Classes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.AnchoredLeading
open WP.External WP.Critical

/-- Two realizations of the SAME original cut with the SAME named genera
have the same original cusp map when a unique positive-genus root anchors
the names. This removes the arbitrary-choice ambiguity explicitly. -/
theorem realization_cusps_unique {n r q m : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (a : Fin q → ℕ) (root : Fin q) (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    {D : MulticurveCutData n r} (R Q : S.Realization D) (hR : R.genus=a) (hQ : Q.genus=a) :
    R.cusps=Q.cusps := by
  have I := R.isomorphism.symm.trans Q.isomorphism
  rw [hR,hQ] at I
  exact unique_genus_root_cusps_eq S hS a root hm hroot hz R.cusps Q.cusps I

theorem anchoredCusps_eq_of_realization
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q m : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (a : Fin q → ℕ) (root : Fin q) (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    (o : AnchoredOrbits T S a (g:=g) (n:=n)) (R : S.Realization (T.cut o.val)) (hR : R.genus=a) :
    anchoredCusps T S a o=R.cusps :=
  realization_cusps_unique S hS a root hm hroot hz (anchoredRealization T S a o) R
    (anchoredRealization_genus T S a o) hR

end WP.V5.Stage1.AnchoredLeading
