import Papers.WP.Proof.Geometry.PlanarFirstMoment.Partition

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical
universe u v w
namespace WP.V5.Stage1.SinglePlanar
open WP.External
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

/-- Original planarSide stability and literal original cusp labels give the
full permissible cusp range, for all physical cutoffs. -/
theorem single_planar_cusp_range (X : G.Moduli g n (fun _ => 0))
    (k : ℕ) (L : ℝ) (gamma : H.Primitive g n X)
    (hgamma : gamma∈H.shortPlanar X k L) : 2≤k ∧ k≤n := by
  obtain ⟨S,hS,hcard⟩ := ((H.mem_shortPlanar X k L gamma).1 hgamma).2
  constructor
  · simpa only [hcard] using H.planar_stable gamma S hS
  · rw [←hcard]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)

/-- All unstable and overflow cusp allocations vanish on the original
finite geometric count; no length restriction or chosen subcatalog. -/
theorem single_planar_count_zero (X : G.Moduli g n (fun _ => 0))
    (k : ℕ) (L : ℝ) (hk : k<2 ∨ n<k) : H.planarCount X k L=0 := by
  rw [H.planarCount_eq_card,Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro gamma hgamma
  obtain ⟨hlo,hhi⟩ := single_planar_cusp_range H X k L gamma hgamma
  omega

end WP.V5.Stage1.SinglePlanar
