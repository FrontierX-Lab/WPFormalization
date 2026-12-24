import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingMoments
import Papers.WP.Proof.Geometry.NonseparatingFirstMoment.Waist
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.Catalog

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositiveSeparatingMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- Literal actual orbit/curve bijection. The positive-genus cut predicate
is the existing two-component cut with both component genera positive. -/
abbrev separatingIndex (X : G.Moduli g n (fun _ => 0)) :=
  Σo : PrimitiveSeparatingOrbit T g n,
    {γ : Fin 1→H.Primitive g n X // T.orbitMem o.val X γ}

def indexToCurve (X : G.Moduli g n (fun _ => 0)) :
    separatingIndex T X → {γ : H.Primitive g n X // IsPositiveGenusSeparating T γ} := fun j =>
  ⟨j.2.val 0,j.1,by
    have he : (fun _ : Fin 1 => j.2.val 0)=j.2.val := by funext i;rw [Fin.eq_zero i]
    rw [he]
    exact j.2.property⟩

lemma indexToCurve_bijective (X : G.Moduli g n (fun _ => 0)) :
    Function.Bijective (indexToCurve T X) := by
  constructor
  · rintro ⟨o,γ⟩ ⟨p,δ⟩ he
    have hv : γ.val=δ.val := by
      have h0 : γ.val 0=δ.val 0 := congrArg Subtype.val he
      funext i
      rw [Fin.eq_zero i]
      exact h0
    have hop : o=p := Subtype.ext (orbitMem_unique T o.val p.val X γ.val γ.property
      (hv ▸ δ.property))
    subst p
    congr 1
    exact Subtype.ext hv
  · rintro ⟨γ,o,ho⟩
    exact ⟨⟨o,⟨fun _ => γ,ho⟩⟩,Subtype.ext rfl⟩

def separatingIndexEquiv (X : G.Moduli g n (fun _ => 0)) :
    separatingIndex T X ≃ {γ : H.Primitive g n X // IsPositiveGenusSeparating T γ} :=
  Equiv.ofBijective (indexToCurve T X) (indexToCurve_bijective T X)

/-- Original finite physical catalog, with its actual cut predicate. -/
def shortFamily (X : G.Moduli g n (fun _ => 0)) (L : ℝ) : Finset (H.Primitive g n X) :=
  (H.shortPrimitive X L).filter (IsPositiveGenusSeparating T)

def curveSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→M) : M := ∑γ∈shortFamily T X L,f (H.length γ)

lemma mem_shortFamily (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (γ : H.Primitive g n X) :
    γ∈shortFamily T X L ↔ H.length γ≤L ∧ IsPositiveGenusSeparating T γ := by
  simp only [shortFamily,Finset.mem_filter,H.mem_shortPrimitive]

/-- Exact weighted curve/orbit dictionary, using the proved actual
positive-genus separating index equivalence and preserving the single physical edge. -/
theorem curveSum_eq_orbitSum (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f : ℝ→ℝ≥0∞) :
    curveSum T X L f=
      ∑o : PrimitiveSeparatingOrbit T g n,T.orbitSum o.val (lengthTest L f) X := by
  let A := {γ : H.Primitive g n X // IsPositiveGenusSeparating T γ}
  let S : Set A := {γ | H.length γ.val≤L}
  let e : S ≃ {γ : H.Primitive g n X // γ∈shortFamily T X L} :=
    {toFun := fun γ => ⟨γ.val.val,(mem_shortFamily T X L _).mpr ⟨γ.property,γ.val.property⟩⟩
     invFun := fun γ => ⟨⟨γ.val,((mem_shortFamily T X L _).mp γ.property).2⟩,
       ((mem_shortFamily T X L _).mp γ.property).1⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  symm
  calc
    _ = ∑'j : separatingIndex T X,(Iic L).indicator f (H.length (j.2.val 0)) := by
      symm
      rw [ENNReal.tsum_sigma',tsum_fintype]
      rfl
    _ = ∑'γ : A,(Iic L).indicator f (H.length γ.val) :=
      (separatingIndexEquiv T X).tsum_eq (fun γ => (Iic L).indicator f (H.length γ.val))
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

lemma curveSum_one_eq_count (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    curveSum T X L (fun _ => (1 : ℝ≥0∞))=primitiveSeparatingWindowSum T X L := by
  rw [curveSum_eq_orbitSum]
  unfold primitiveSeparatingWindowSum
  apply Finset.sum_congr rfl
  intro o _
  apply tsum_congr
  intro γ
  have he : (∀i : Fin 1,H.length (γ.val i)∈Icc 0 L) ↔ H.length (γ.val 0)≤L := by
    constructor
    · intro hh
      exact (hh 0).2
    · intro hh i
      rw [Fin.eq_zero i]
      exact ⟨(H.length_pos _).le,hh⟩
  simp only [lengthTest,pantsWindowTest,he]
  by_cases hh : H.length (γ.val 0)≤L <;> simp [Set.indicator,hh]

variable (MI : MirzakhaniIntegration G H T)

include MI in
lemma curveSum_measurable (L : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => curveSum T X L f) := by
  simp_rw [curveSum_eq_orbitSum]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf))

end WP.V5.Stage1.PositiveSeparatingMean
