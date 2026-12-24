import Papers.WP.Proof.Spectral.Hecke.Group.InvolutionIndexTwo

/-! Explicit two-coset enumeration from proved group facts. No series,
critical-exponent or desired asymptotic property is a field. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
namespace WP.V5.Spectral.HeckePoincareProof
variable {G : Type*} [Group G]

/-- The representative is the literal involution, not an arbitrary chosen
coset representative whose basepoint displacement would be unknown. -/
def twoCosetEquiv (H K : Subgroup G) (hKH : K ≤ H) (t : G)
    (htH : t∈H) (ht : t*t=1) (hnt : t∉K)
    (hcover : ∀ x∈H, x∈K ∨ t*x∈K) : H ≃ Bool×K where
  toFun x := if hx : (x:G)∈K then (false,⟨x,hx⟩)
    else (true,⟨t*x,(hcover x x.property).resolve_left hx⟩)
  invFun p := if p.1 then ⟨t*p.2,H.mul_mem htH (hKH p.2.property)⟩
    else ⟨p.2,hKH p.2.property⟩
  left_inv := by
    intro x
    by_cases hx : (x:G)∈K
    · simp only [dite_eq_left hx,Bool.false_eq_true,↓reduceIte]
    · simp only [dite_eq_right hx,↓reduceIte]
      apply Subtype.ext
      change t*(t*x)=x
      rw [←mul_assoc,ht,one_mul]
  right_inv := by
    rintro ⟨b,k⟩
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,dite_eq_left k.property]
    · have hnot : t*(k:G)∉K := by
        intro h
        apply hnt
        have h':=K.mul_mem h (K.inv_mem k.property)
        simpa only [mul_assoc,mul_inv_cancel,mul_one] using h'
      simp only [↓reduceIte,dite_eq_right hnot]
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change t*(t*k)=k
        rw [←mul_assoc,ht,one_mul]

end WP.V5.Spectral.HeckePoincareProof
