import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoUniform

/-! The same two disjoint transitions preserve a narrow interval of possible minima. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux

def bandChain (K R : ℕ) (D : ℤ) (ps : List ℤ) (x : ℤ) (t : Forest) : Prop :=
  Chain K R D ps x t ∧ -D - 2 * K * R < floorLabel t x

def bandAscent (K R : ℕ) (D : ℤ) (ps : List ℤ) (x : ℤ) (t : Forest) : Prop :=
  Ascent K R D ps x t ∧ -D - 2 * K * R < floorLabel t x

def chainMass (K R : ℕ) (D : ℤ) (ps : List ℤ) (x : ℤ) := amount (bandChain K R D ps x)

def ascentMass (K R : ℕ) (D : ℤ) (ps : List ℤ) (x : ℤ) := amount (bandAscent K R D ps x)

variable {K R : ℕ} {D x p : ℤ}

theorem chain_step (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hmin : 2000 * band K R ≤ D)
    (hx : 3 * band K R < x ∧ x < 5 * band K R) (hp : legal K R p) (ps : List ℤ) :
    keep (band K R) * (∑ i, chainMass K R D (p :: ps) (offspring x i)) * keep (band K R) / 12 +
      keep (band K R) * (∑ i, chainMass K R D ps (offspring x i)) * rate (band K R) / 12 ≤
      chainMass K R D (p :: ps) x := by
  let L := spare K R x
  let W := wall K R (x - p)
  let C := fun i => bandChain K R D (p :: ps) (offspring x i)
  let C' := fun i => bandChain K R D ps (offspring x i)
  have hl (t : Forest) (h : L t) : -D < floorLabel t x :=
    lt_of_le_of_lt (neg_le_neg hD) (spare_safe h)
  have ht (i t) (h : C i t) : floorLabel t (offspring x i) ≤ -D := h.1.hits
  have ht' (i t) (h : C' i t) : floorLabel t (offspring x i) ≤ -D := h.1.hits
  have h₁ := attached_lower L L C hl ht
  have h₂ := attached_lower L W C' hl ht'
  have hd := attached_disjoint L L W C C' hl ht ht' (spare_not_wall hp x)
  have hk := keep_spare (band_large hK hR) hx.1
  have h₀ := zero_le_one.trans (keep_bounds (band_large hK hR)).1
  have hb (F : Fin 3 → Forest → Prop) : 0 ≤ ∑ i, amount (F i) :=
    Finset.sum_nonneg fun _ _ => amount_nonneg _
  refine le_trans (b := amount (attached L L C) + amount (attached L W C')) ?_ ?_
  · refine add_le_add (le_trans ?_ h₁) (le_trans ?_ h₂)
    · exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hk (hb C))
        hk h₀ (mul_nonneg (amount_nonneg L) (hb C))) (by norm_num)
    · exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hk (hb C'))
        (rate_wall hK hR hx hp) (by unfold rate; positivity)
        (mul_nonneg (amount_nonneg L) (hb C'))) (by norm_num)
  · rw [amount_disjoint hd]
    apply amount_mono
    rintro u (⟨l, i, t, r, hL, hC, hR, rfl⟩ | ⟨l, i, t, r, hL, hC, hR, rfl⟩)
    · refine ⟨Chain.idle hx (spare_safe hL) (spare_safe hR) hC.1, ?_⟩
      rw [graft_floor]
      have h₁ := hl l hL
      have h₂ := hl r hR
      have h₃ := hC.2
      have h₄ : 0 ≤ 2 * (K : ℤ) * R := by positivity
      omega
    · refine ⟨Chain.step hx (spare_safe hL) hR hC.1, ?_⟩
      rw [graft_floor]
      have h₁ := hl l hL
      have h₂ := hR.2.2.1
      have h₃ := hC.2
      have h₄ : 0 ≤ 2 * (K : ℤ) * R := by positivity
      have h₅ := floor_shift r 0 x
      rw [zero_add] at h₅
      have h₆ : (height K R : ℤ) = 20 * band K R := by
        unfold height band
        push_cast
        ring
      have h₇ : 0 ≤ band K R := by unfold band; positivity
      omega

theorem ascent_step (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hx : -((K : ℤ) * R / 2) < x ∧ x < 4 * band K R) (ps : List ℤ) :
    keep (band K R) * (∑ i, ascentMass K R D ps (offspring x i)) * keep (band K R) / 12 ≤
      ascentMass K R D ps x := by
  let L := safe K R x
  let C := fun i => bandAscent K R D ps (offspring x i)
  have hl (t : Forest) (h : L t) : -D < floorLabel t x :=
    lt_of_le_of_lt (neg_le_neg hD) h
  have ht (i t) (h : C i t) : floorLabel t (offspring x i) ≤ -D := h.1.hits
  have hk := keep_safe (band_large hK hR) hx.1
  have h₀ := zero_le_one.trans (keep_bounds (band_large hK hR)).1
  have hb : 0 ≤ ∑ i, amount (C i) := Finset.sum_nonneg fun _ _ => amount_nonneg _
  refine le_trans ?_ ((attached_lower L L C hl ht).trans ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hk hb)
      hk h₀ (mul_nonneg (amount_nonneg L) hb)) (by norm_num)
  · apply amount_mono
    rintro u ⟨l, i, t, r, hL, hC, hR, rfl⟩
    refine ⟨Ascent.step hx hL hR hC.1, ?_⟩
    rw [graft_floor]
    have h₁ := hl l hL
    have h₂ := hl r hR
    have h₃ := hC.2
    have h₄ : 0 ≤ 2 * (K : ℤ) * R := by positivity
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
