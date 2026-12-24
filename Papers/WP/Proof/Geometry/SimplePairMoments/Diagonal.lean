import Papers.WP.Proof.Geometry.SimplePairMoments.Catalog

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimplePairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

/-- The actual diagonal subcatalog contains each original curve once. -/
def diagonalEquiv (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    {p : Pair H X L // Diagonal H p} ≃ Curve H X L where
  toFun p:=p.val.1
  invFun γ:=⟨(γ,γ),rfl⟩
  left_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext p.property
  right_inv _:=rfl

def diagonalWeightSum (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f1 f2 : ℝ→ℝ) : ℝ :=
  selectedSum H X L (Diagonal H) (fun x => f1 (x 0)*f2 (x 1))

/-- Exact physical diagonal-pair identity; no moment hypothesis is used. -/
theorem diagonalWeightSum_eq_single (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f1 f2 : ℝ→ℝ) :
    diagonalWeightSum H X L f1 f2=simpleSum H X L (fun t => f1 t*f2 t) := by
  rw [diagonalWeightSum,selectedSum_eq_subtype]
  calc
    _ = ∑p : {p : Pair H X L // Diagonal H p},f1 (H.length p.val.1.val)*f2 (H.length p.val.1.val) := by
      apply Finset.sum_congr rfl
      intro p _
      change f1 (H.length p.val.1.val)*f2 (H.length p.val.2.val)=_
      rw [p.property]
    _ = ∑γ : Curve H X L,f1 (H.length γ.val)*f2 (H.length γ.val) :=
      Equiv.sum_comp (diagonalEquiv H X L) (fun γ => f1 (H.length γ.val)*f2 (H.length γ.val))
    _ = _ := curve_sum H X L (fun t => f1 t*f2 t)

lemma diagonalWeightSum_self_nonneg (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→ℝ) :
    0≤diagonalWeightSum H X L f f := by
  rw [diagonalWeightSum_eq_single]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

variable (T : MulticurveTopology.{u,v,w,z} G H)

/-- The original square splits on actual ordered pairs before taking
expectations. The last two terms retain the original ordered slots. -/
theorem simpleSquare_eq_three (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→ℝ) :
    (simpleSum H X L f)^2=diagonalWeightSum H X L f f+
      selectedSum H X L (Disjoint H T) (fun x => f (x 0)*f (x 1))+
      selectedSum H X L (Nondisjoint H T) (fun x => f (x 0)*f (x 1)) := by
  rw [pow_two,←pairSum_product H X L f f,pairSum_eq_three H T]
  rfl

end WP.V5.Stage1.SimplePairs
