import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldCoveringIntegral
import Mathlib.MeasureTheory.Constructions.Pi

/-! The product of the actual finite child orbifold charts has the product
isotropy order and the full product measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.BoundaryRelabelProposal

variable {I : Type*} [Fintype I] {K X Q : I → Type*}
  [∀ i, Group (K i)] [∀ i, MulAction (K i) (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Q i)]

private def chartProductStabilizerEquiv (L : ∀ i, Subgroup (K i)) :
    (Subgroup.pi univ L) ≃ (∀ i, L i) where
  toFun a i := ⟨a.val i, (Subgroup.mem_pi univ).mp a.property i (mem_univ i)⟩
  invFun a := ⟨fun i => (a i).val, (Subgroup.mem_pi univ).mpr (fun i _ => (a i).property)⟩
  left_inv _ := Subtype.ext (funext (fun _ => rfl))
  right_inv _ := funext (fun _ => Subtype.ext rfl)

omit [Fintype I] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Q i)] in
private theorem product_image_pi (π : ∀ i, X i → Q i) (D : ∀ i, Set (X i)) :
    (fun x i => π i (x i)) '' univ.pi D = univ.pi fun i => π i '' D i := by
  classical
  ext q
  rw [mem_univ_pi]
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    exact ⟨x i,(mem_univ_pi.mp hx) i,rfl⟩
  · intro hq
    choose x hx hEq using hq
    exact ⟨x,mem_univ_pi.mpr hx,funext hEq⟩

/-- Product charts compute the original child-product quotient measure
with the actual product of finite stabilizers. -/
def measuredOrbitCharts_pi
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Q i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (π : ∀ i, X i → Q i) (hπ : ∀ i, Measurable (π i))
    (C : ∀ i, MeasuredOrbitCharts (K i) (μ i) (π i) (ν i)) :
    MeasuredOrbitCharts (∀ i, K i) (Measure.pi μ)
      (fun x i => π i (x i)) (Measure.pi ν) := by
  classical
  let j := (exists_surjective_nat (I → ℕ)).choose
  have hj : Function.Surjective j := (exists_surjective_nat (I → ℕ)).choose_spec
  let D (n : ℕ) (i : I) := (C i).domain (j n i)
  let L (n : ℕ) (i : I) := (C i).stabilizer (j n i)
  let π' (x : ∀ i, X i) : ∀ i, Q i := fun i => π i (x i)
  have hFin (n : ℕ) : Finite (Subgroup.pi univ (L n)) := by
    let _ (i : I) : Finite (L n i) := (C i).finite (j n i)
    exact Finite.of_equiv (∀ i, L n i) (chartProductStabilizerEquiv (L n)).symm
  have hNat (n : ℕ) : Nat.card (Subgroup.pi univ (L n)) = ∏ i, Nat.card (L n i) :=
    (Nat.card_congr (chartProductStabilizerEquiv (L n))).trans Nat.card_pi
  refine {
    domain := fun n => univ.pi (D n)
    stabilizer := fun n => Subgroup.pi univ (L n)
    finite := hFin
    measurable_domain := fun n => MeasurableSet.univ_pi fun i => (C i).measurable_domain (j n i)
    measurable_image := fun n => by
      rw [product_image_pi]
      exact MeasurableSet.univ_pi (fun i => (C i).measurable_image (j n i))
    invariant := ?_
    separated := ?_
    cover := ?_
    measure_eq := ?_ }
  · intro n a
    have he (i : I) := (C i).invariant (j n i) ((chartProductStabilizerEquiv (L n)) a i)
    change (fun x i => a.val i • x i) '' univ.pi (D n) = _
    rw [product_image_pi]
    exact congrArg (fun Z : ∀ i, Set (X i) => univ.pi Z) (funext he)
  · intro n a ha
    have hi : ∃ i, a i ∉ L n i := by
      by_contra! h
      exact ha ((Subgroup.mem_pi univ).mpr (fun i _ => h i))
    obtain ⟨i,hi⟩ := hi
    apply disjoint_left.mpr
    rintro y ⟨z,hz,rfl⟩ hy
    exact disjoint_left.mp ((C i).separated (j n i) (a i) hi)
      ⟨z i,mem_univ_pi.mp hz i,rfl⟩ (mem_univ_pi.mp hy i)
  · apply eq_univ_of_forall
    intro q
    have h (i : I) : ∃ m, ∃ z ∈ (C i).domain m, π i z = q i := by
      exact mem_iUnion.mp ((C i).cover.symm ▸ mem_univ (q i))
    choose m z hz hq using h
    obtain ⟨n,rfl⟩ := hj m
    exact mem_iUnion.mpr ⟨n,z,mem_univ_pi.mpr hz,funext hq⟩
  · intro n
    let B (i : I) := π i '' D n i
    let η (i : I) := ((μ i).restrict (D n i)).map (π i)
    let w (i : I) : ℝ≥0∞ := (Nat.card (L n i) : ℝ≥0∞)⁻¹
    have hChild (i : I) : (ν i).restrict (B i) = w i • η i := (C i).measure_eq (j n i)
    let _ : ∀ i, SigmaFinite (η i) := fun i => by
      let _ : Finite (L n i) := (C i).finite (j n i)
      have hw₀ : w i ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have hwT : w i ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.card_pos (α := L n i)).ne')
      have h : η i = (w i)⁻¹ • (ν i).restrict (B i) := by
        rw [hChild,smul_smul,ENNReal.inv_mul_cancel hw₀ hwT,one_smul]
      have hc : (↑((w i)⁻¹).toNNReal : ℝ≥0∞) = (w i)⁻¹ :=
        ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hw₀)
      rw [h,← hc]
      exact inferInstanceAs (SigmaFinite (((w i)⁻¹).toNNReal • (ν i).restrict (B i)))
    have hw : ((Nat.card (Subgroup.pi univ (L n)) : ℝ≥0∞))⁻¹ = ∏ i, w i := by
      let _ : Finite (Subgroup.pi univ (L n)) := hFin n
      let a : ℝ≥0∞ := Nat.card (Subgroup.pi univ (L n))
      have ha : a = ∏ i, (Nat.card (L n i) : ℝ≥0∞) := by
        exact (congrArg (fun j : ℕ => (j : ℝ≥0∞)) (hNat n)).trans (Nat.cast_prod _ _)
      have hone : a * (∏ i, w i) = 1 := by
        rw [ha,← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro i _
        let _ : Finite (L n i) := (C i).finite (j n i)
        exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.card_pos (α := L n i)).ne')
          (ENNReal.natCast_ne_top _)
      change a⁻¹ = _
      calc
        _ = a⁻¹ * (a * (∏ i, w i)) := by rw [hone,mul_one]
        _ = _ := by
          rw [← mul_assoc,ENNReal.inv_mul_cancel
            (by exact_mod_cast (Nat.card_pos (α := Subgroup.pi univ (L n))).ne') (ENNReal.natCast_ne_top _),one_mul]
    have hMeasure : ((Measure.pi μ).restrict (univ.pi (D n))).map π' = Measure.pi η := by
      rw [Measure.restrict_pi_pi]
      exact Measure.pi_map_pi (fun i => (hπ i).aemeasurable)
    change (Measure.pi ν).restrict (π' '' univ.pi (D n)) =
      ((Nat.card (Subgroup.pi univ (L n)) : ℝ≥0∞))⁻¹ •
        ((Measure.pi μ).restrict (univ.pi (D n))).map π'
    rw [hw,hMeasure,product_image_pi π (D n),Measure.restrict_pi_pi]
    refine Measure.pi_eq fun E _ => ?_
    rw [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hChild,Measure.smul_apply,smul_eq_mul]

end WP.V5.BoundaryRelabelProposal
