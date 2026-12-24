import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeBudget

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open WP WP.V5.Spectral.RetainedProof

abbrev FixedComplexityTypes (T : ℝ) (m : ℕ) :=
  {q : HuangCarrierTypes T // carrierComplexity q.val.1 q.val.2.1 q.val.2.2 = m}

lemma fixed_type_euler (T : ℝ) (m : ℕ) (q : FixedComplexityTypes T m) :
    2*(q.val.val.1 : ℕ)+(q.val.val.2.1 : ℕ)+(q.val.val.2.2 : ℕ)=m+2 := by
  have hs := q.val.property.2.1
  have hm := q.property
  unfold Stable at hs
  unfold carrierComplexity at hm
  omega

/-- At fixed actual Euler complexity, genus and cusp count determine the
boundary count. This is the source quadratic bound, without the older cubic
support-alphabet loss. -/
theorem fixed_complexity_type_card (T : ℝ) (m : ℕ) :
    Fintype.card (FixedComplexityTypes T m) ≤ (m+2)^2 := by
  classical
  let e : FixedComplexityTypes T m → Fin (m+2) × Fin (m+2) := fun q =>
    (⟨q.val.val.1,by have he := fixed_type_euler T m q; have hk := q.val.property.1; omega⟩,
      ⟨q.val.val.2.1,by have he := fixed_type_euler T m q; have hk := q.val.property.1; omega⟩)
  have he : Function.Injective e := by
    intro q r hqr
    have hh : (q.val.val.1 : ℕ)=(r.val.val.1 : ℕ) := congrArg (fun z : Fin (m+2) × Fin (m+2) => (z.1 : ℕ)) hqr
    have ha : (q.val.val.2.1 : ℕ)=(r.val.val.2.1 : ℕ) := congrArg (fun z : Fin (m+2) × Fin (m+2) => (z.2 : ℕ)) hqr
    have hk : (q.val.val.2.2 : ℕ)=(r.val.val.2.2 : ℕ) := by
      have hq := fixed_type_euler T m q
      have hr := fixed_type_euler T m r
      omega
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext hh
    · exact Prod.ext (Fin.ext ha) (Fin.ext hk)
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Fintype.card_le_of_injective e he

lemma fixed_complexity_boundary_count (T : ℝ) (m : ℕ) (q : FixedComplexityTypes T m) :
    (q.val.val.2.2 : ℕ) ≤ m+2 := by
  have he := fixed_type_euler T m q
  omega
end WP.V5.Spectral.RecordsProof
