import Papers.WP.Proof.Geometry.SourcePrimitiveAxisShifts

/-! Coincident lifts identify the original unoriented primitive classes. -/

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane

namespace WP.External.HyperbolicPacking

private theorem eq_shift_or_reverse (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (h : range b ⊆ range a) :
    ∃ c : ℝ, (∀ t, b t = a (c + t)) ∨ (∀ t, b t = a (c - t)) := by
  let f (t : ℝ) := (h (mem_range_self t)).choose
  have hf (t : ℝ) : a (f t) = b t := (h (mem_range_self t)).choose_spec
  have hi (s t : ℝ) : dist (f s) (f t) = dist s t := by
    rw [← ha.dist_eq, hf, hf, hb.dist_eq]
  have h0 (t : ℝ) : (f t - f 0) ^ 2 = t ^ 2 := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) (hi t 0)
    simpa only [Real.dist_eq, sub_zero, sq_abs] using hsq
  have h1 (t : ℝ) : (f t - f 1) ^ 2 = (t-1) ^ 2 := by
    have hsq := congrArg (fun x : ℝ => x ^ 2) (hi t 1)
    simpa only [Real.dist_eq, sq_abs] using hsq
  have hcase : f 1 = f 0 + 1 ∨ f 1 = f 0 - 1 := by
    have hh : (f 1 - f 0 - 1) * (f 1 - f 0 + 1) = 0 := by nlinarith only [h0 1]
    exact (mul_eq_zero.mp hh).imp (fun he => by linarith) (fun he => by linarith)
  refine ⟨f 0, hcase.imp (fun hp t => ?_) (fun hm t => ?_)⟩
  · have hh := h1 t
    rw [hp] at hh
    have he : f t = f 0 + t := by nlinarith only [h0 t, hh]
    rw [← he, hf]
  · have hh := h1 t
    rw [hm] at hh
    have he : f t = f 0 - t := by nlinarith only [h0 t, hh]
    rw [← he, hf]


/-- Keep the exact affine relation between two written isometric
parametrizations of one actual geodesic line. -/
theorem actual_coincident_axis_parameters (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (h : range b ⊆ range a) :
    ∃ c : ℝ, (∀ t, b t = a (c + t)) ∨ (∀ t, b t = a (c - t)) :=
  eq_shift_or_reverse a b ha hb h

/-- A deck translate of one original primitive axis coincides with another
only in the same original unoriented primitive class. -/
theorem PrimitiveGeometry.eq_of_axis_range_eq_translated {S : QuotientSurface.{u}}
    (C : PrimitiveGeometry.{u, v} S) (α β : C.Primitive) (d : S.Γ)
    (h : range (fun t => d.val ((C.representative β).axis t)) =
      range (C.representative α).axis) : α = β := by
  let a := C.representative α
  let b := C.representative β
  let c (t : ℝ) := d.val (b.axis t)
  let e := d * b.deck * d⁻¹
  have he (t : ℝ) : e.val (c t) = c (t + b.period) := by
    change d.val (b.deck.val (d.val.symm (d.val (b.axis t)))) = _
    rw [d.val.symm_apply_apply, b.translates]
  have hpe : primitiveElement S.Γ e := by
    intro δ m hm hroot
    apply b.primitive (d⁻¹ * δ * d) m hm
    calc
      _ = d⁻¹ * δ ^ m * d := by
        simpa only [inv_inv] using (conj_pow (i := m) (a := d⁻¹) (b := δ))
      _ = b.deck := by rw [hroot]; dsimp [e]; group
  have hSigned : ∃ q : ℝ, ∀ t, e.val (a.axis t) = a.axis (t + q) := by
    obtain ⟨s, hs | hs⟩ := eq_shift_or_reverse a.axis c a.isometry
      (d.val.isometry.comp b.isometry) h.subset
    · refine ⟨b.period, fun t => ?_⟩
      have h1 : c (t - s) = a.axis t := by rw [hs]; congr 1; ring
      have h2 : c (t - s + b.period) = a.axis (t + b.period) := by rw [hs]; congr 1; ring
      exact (congrArg e.val h1.symm).trans ((he _).trans h2)
    · refine ⟨-b.period, fun t => ?_⟩
      have h1 : c (s - t) = a.axis t := by rw [hs]; congr 1; ring
      have h2 : c (s - t + b.period) = a.axis (t + -b.period) := by rw [hs]; congr 1; ring
      exact (congrArg e.val h1.symm).trans ((he _).trans h2)
  obtain ⟨q, hq⟩ := hSigned
  have hr := S.eq_or_inv_of_axis_shifts a.axis a.isometry
    (by rintro z ⟨t,rfl⟩; exact a.in_domain t) a.deck e a.period q a.period_pos
    a.translates hq a.primitive hpe
  rw [← C.class_representative α, ← C.class_representative β]
  apply (C.class_eq_iff a b).mpr
  refine ⟨d⁻¹, hr.imp (fun h => ?_) (fun h => ?_)⟩
  · change d * b.deck * d⁻¹ = a.deck at h
    rw [← h]
    group
  · change d * b.deck * d⁻¹ = a.deck⁻¹ at h
    rw [← h]
    group

end WP.External.HyperbolicPacking
