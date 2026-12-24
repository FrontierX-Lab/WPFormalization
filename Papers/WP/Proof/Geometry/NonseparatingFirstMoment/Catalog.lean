import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingRare
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.Catalog

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.NonseparatingMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- Original finite physical catalog; the predicate is the canonical actual
one-edge cut with one component, not planarSide=none. -/
def shortFamily (X : G.Moduli g n (fun _ => 0)) (L : ℝ) : Finset (H.Primitive g n X) :=
  (H.shortPrimitive X L).filter (IsNonseparating T)

def curveSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→M) : M := ∑γ∈shortFamily T X L,f (H.length γ)

lemma mem_shortFamily (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (γ : H.Primitive g n X) :
    γ∈shortFamily T X L ↔ H.length γ≤L ∧ IsNonseparating T γ := by
  simp only [shortFamily,Finset.mem_filter,H.mem_shortPrimitive]

/-- Exact weighted curve/orbit dictionary, reusing the canonical actual
nonseparating index equivalence and preserving the single physical edge. -/
theorem curveSum_eq_orbitSum (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→ℝ≥0∞) :
    curveSum T X L f=
      ∑o : NonseparatingOrbit T g n,T.orbitSum o.val (lengthTest L f) X := by
  let A := {γ : H.Primitive g n X // IsNonseparating T γ}
  let S : Set A := {γ | H.length γ.val≤L}
  let e : S ≃ {γ : H.Primitive g n X // γ∈shortFamily T X L} :=
    {toFun := fun γ => ⟨γ.val.val,(mem_shortFamily T X L _).mpr ⟨γ.property,γ.val.property⟩⟩
     invFun := fun γ => ⟨⟨γ.val,((mem_shortFamily T X L _).mp γ.property).2⟩,
       ((mem_shortFamily T X L _).mp γ.property).1⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  symm
  calc
    _ = ∑'j : NonseparatingIndex T X,(Iic L).indicator f (H.length (j.2.val 0)) := by
      symm
      rw [ENNReal.tsum_sigma',tsum_fintype]
      rfl
    _ = ∑'γ : A,(Iic L).indicator f (H.length γ.val) :=
      (nonseparatingIndexEquiv T X).tsum_eq (fun γ => (Iic L).indicator f (H.length γ.val))
    _ = ∑'γ : A,S.indicator (fun γ => f (H.length γ.val)) γ := by
      apply tsum_congr
      intro γ
      by_cases hγ : H.length γ.val≤L <;> simp [Set.indicator,S,hγ]
    _ = ∑'γ : S,f (H.length γ.val.val) := (tsum_subtype S (fun γ => f (H.length γ.val))).symm
    _ = ∑'γ : {γ : H.Primitive g n X //γ∈shortFamily T X L},f (H.length γ.val) :=
      e.tsum_eq (fun γ => f (H.length γ.val))
    _ = _ := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (shortFamily T X L) (fun _ => Iff.rfl) (fun γ => f (H.length γ))).symm

lemma curveSum_one_eq_count (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (hL : 0≤L) :
    curveSum T X L (fun _ => (1 : ℝ≥0∞))=primitiveNonseparatingWindowSum T X L := by
  rw [primitiveNonseparatingWindowSum_eq_card T X L hL]
  simp only [curveSum,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  symm
  calc
    _ = Nat.card {γ : H.Primitive g n X // γ∈shortFamily T X L} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun γ => (mem_shortFamily T X L γ).symm))
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]

variable (MI : MirzakhaniIntegration G H T)

include MI in
lemma curveSum_measurable (L : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f) := by
  simp_rw [curveSum_eq_orbitSum]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf))

end WP.V5.Stage1.NonseparatingMean
