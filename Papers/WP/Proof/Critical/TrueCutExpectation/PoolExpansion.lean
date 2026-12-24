import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue

/-! Exact finite expansion of the ACTUAL true bad pool. This is a numerical
isomorphism-class partition, not an identification of old tuple orbit tags. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal
namespace WP.V5.Stage1.TrueCutExpectation
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open TrueCutRecording
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A) {g n : ℕ}
local notation "B" X:max => A.model g n X
local notation "l" X:max => CoherentLift.chosenSourceLift (BorderedGeometry.surface (B X))
local instance (X : G.Moduli g n (fun _=>0)) : DiscreteTopology (l X).group :=
  CoherentLift.source_lift_discrete (B X).surface (l X)
local instance (X : G.Moduli g n (fun _=>0)) : IsCancelSMul (l X).group ℍ :=
  CoherentLift.source_lift_free (B X).surface (l X)

def weightedShapeCount
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    (r : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑o : T.Orbit g n r,(rootWeight (T.cut o) C:ℝ≥0∞)*
    trueShapeLengthSum A hcA β (T.cut o) W (fun _=>1) X

theorem record_card_eq_weighted_shapes
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    (r : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _=>0)) :
    (Fintype.card (Record (B X) (hcA g n X) (l X) (β X) r W C):ℝ≥0∞)=
      weightedShapeCount A T hcA β r W C X := by
  calc
    _ = ∑σ : Window (B X) r W,
        (rootWeight (descriptor (B X) (hcA g n X) (l X) (β X) σ) C:ℝ≥0∞) := by
      change (Fintype.card (Sigma fun σ : Window (B X) r W=>BadRoot (B X) (hcA g n X) (l X) (β X) σ C):ℝ≥0∞)=_
      rw [←Nat.card_eq_fintype_card,Nat.card_sigma,Nat.cast_sum]
      simp only [Nat.card_eq_fintype_card]
      simp only [actualRoot_card]
    _ = ∑σ : Window (B X) r W,∑o : T.Orbit g n r,
        if Nonempty ((descriptor (B X) (hcA g n X) (l X) (β X) σ).Isomorphism (T.cut o))
        then (rootWeight (T.cut o) C:ℝ≥0∞) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      exact (weighted_catalogue_partition A T hcA X (β X) σ C).symm
    _ = ∑o : T.Orbit g n r,∑σ : Window (B X) r W,
        if Nonempty ((descriptor (B X) (hcA g n X) (l X) (β X) σ).Isomorphism (T.cut o))
        then (rootWeight (T.cut o) C:ℝ≥0∞) else 0 := Finset.sum_comm
    _ = _ := by
      unfold weightedShapeCount
      apply Finset.sum_congr rfl
      intro o _
      rw [trueShapeLengthSum,tsum_fintype,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp

def weightedPoolCount
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    (K : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑r : PositiveCutSize K,weightedShapeCount A T hcA β r.val.val W C X

theorem true_pool_eq_weighted_shapes
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    (K : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _=>0)) :
    poolCount (B X) (hcA g n X) (l X) (β X) W C K=
      weightedPoolCount A T hcA β K W C X := by
  unfold poolCount
  rw [←Nat.card_eq_fintype_card,Nat.card_sigma,Nat.cast_sum]
  simp only [Nat.card_eq_fintype_card,weightedPoolCount,
    record_card_eq_weighted_shapes A T hcA β]

end WP.V5.Stage1.TrueCutExpectation
