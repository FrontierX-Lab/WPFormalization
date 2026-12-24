import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FNCuffBaseEquiv
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ElementaryMoveMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FibreDerivativeMeasurable

/-! In the literal one-cuff base coordinates, measurable critical fibres
and the absolute crossed derivatives give the original base measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Function MeasureTheory
open WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.BoundaryRelabelProposal

variable {g n : ℕ} (i : Fin (pantsDimension g n))

abbrev FNCuffBase (i : Fin (pantsDimension g n)) := (OtherCuffVector i × ℝ) × ℝ

def fnCuffPositiveBase (i : Fin (pantsDimension g n)) : Set (FNCuffBase i) :=
  {p | (∀ j, 0 < p.1.1 j) ∧ 0 < p.1.2}

theorem fnCuffPositiveBase_measurable : MeasurableSet (fnCuffPositiveBase i) := by
  let u : FNCuffBase i → FNCuffCoordinates i := fun p => (p,0)
  have hu : Measurable u := measurable_id.prodMk (measurable_const (a := (0 : OtherCuffVector i)))
  exact (fnCuffPositiveSet_measurable i).preimage hu

/-- The finite common length coordinates are retained exactly. Both
derivatives are evaluated in the original one-dimensional twist fibres. -/
theorem actual_one_cuff_base_measurePreserving
    (B : FNCuffBase i ≃ᵐ FNCuffBase i)
    (hDomain : B '' fnCuffPositiveBase i = fnCuffPositiveBase i)
    (hCommon : ∀ p ∈ fnCuffPositiveBase i, (B p).1.1 = p.1.1)
    (d₀ d₁ : OtherCuffVector i × ℝ → ℝ → ℝ)
    (hD₀ : ∀ x : OtherCuffVector i × ℝ, (x,0) ∈ fnCuffPositiveBase i →
      (∀ t, HasDerivAt (fun s => (B (x,s)).1.2) (d₀ x t) t) ∧
      Continuous (d₀ x) ∧ {t | d₀ x t = 0}.Subsingleton)
    (hD₁ : ∀ x : OtherCuffVector i × ℝ, (x,0) ∈ fnCuffPositiveBase i →
      (∀ t, HasDerivAt (fun s => (B.symm (x,s)).1.2) (d₁ x t) t) ∧
      Continuous (d₁ x) ∧ {t | d₁ x t = 0}.Subsingleton)
    (hReciprocal : ∀ p ∈ fnCuffPositiveBase i, |d₀ p.1 p.2| = |d₁ (B p).1 (B p).2|) :
    MeasurePreserving B (volume.restrict (fnCuffPositiveBase i))
      (volume.restrict (fnCuffPositiveBase i)) := by
  let C := fnCuffPositiveBase i
  let f₀ (x : OtherCuffVector i × ℝ) (t : ℝ) := (B (x,t)).1.2
  let f₁ (x : OtherCuffVector i × ℝ) (t : ℝ) := (B.symm (x,t)).1.2
  let d₀' (x : OtherCuffVector i × ℝ) (t : ℝ) := C.indicator (fun p => d₀ p.1 p.2) (x,t)
  let d₁' (x : OtherCuffVector i × ℝ) (t : ℝ) := C.indicator (fun p => d₁ p.1 p.2) (x,t)
  have hC : MeasurableSet C := fnCuffPositiveBase_measurable i
  have hF₀ : Measurable (fun p : FNCuffBase i => f₀ p.1 p.2) := B.measurable.fst.snd
  have hF₁ : Measurable (fun p : FNCuffBase i => f₁ p.1 p.2) := B.symm.measurable.fst.snd
  have hd₀ : Measurable (fun p : FNCuffBase i => d₀' p.1 p.2) :=
    measurable_zero_extended_fibre_derivative f₀ d₀ C hC hF₀
      (fun p hp => (hD₀ p.1 (show (p.1,0) ∈ C from hp)).1 p.2)
  have hd₁ : Measurable (fun p : FNCuffBase i => d₁' p.1 p.2) :=
    measurable_zero_extended_fibre_derivative f₁ d₁ C hC hF₁
      (fun p hp => (hD₁ p.1 (show (p.1,0) ∈ C from hp)).1 p.2)
  have hSame₀ (x : OtherCuffVector i × ℝ) (hx : (x,0) ∈ C) : d₀' x = d₀ x :=
    funext fun t => indicator_of_mem (show (x,t) ∈ C from hx) _
  have hSame₁ (x : OtherCuffVector i × ℝ) (hx : (x,0) ∈ C) : d₁' x = d₁ x :=
    funext fun t => indicator_of_mem (show (x,t) ∈ C from hx) _
  apply elementary_move_measurePreserving volume f₀ f₁ d₀' d₁' B C C hC hC hDomain
    (measurable_fst.prodMk hF₀) (measurable_fst.prodMk hF₁) hd₀ hd₁
  · rintro x ⟨t,ht⟩
    rw [hSame₀ x ht]
    exact hD₀ x ht
  · rintro x ⟨t,ht⟩
    rw [hSame₁ x ht]
    exact hD₁ x ht
  · intro p hp
    change (p.1,(B p).1.2) = (((B p).1.1,(B.symm (B p)).1.2),(B p).1.2)
    rw [B.symm_apply_apply,hCommon p hp]
  · intro p hp
    have hBp : B p ∈ C := by
      change B p ∈ fnCuffPositiveBase i
      rw [← hDomain]
      exact mem_image_of_mem B hp
    rw [hSame₀ p.1 hp,hSame₁ (B p).1 hBp]
    exact hReciprocal p hp

#print axioms actual_one_cuff_base_measurePreserving

end WP.V5.BoundaryRelabelProposal
