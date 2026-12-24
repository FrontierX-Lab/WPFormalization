import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Mathlib.Topology.Order.IntermediateValue

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology Filter

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open Axial Axial.Classification PrimitiveAxisBridge

/-- The original geodesic convexity keeps the actual inverse-Klein chord inside the domain. -/
lemma kleinSegment_mem (C : Set ℍ) (hconv : GeodesicallyConvex C) (p q : ℍ)
    (hp : p ∈ C) (hq : q ∈ C) (t : Set.Icc (0 : ℝ) 1) : kleinSegment p q t ∈ C := by
  by_cases hpq : p = q
  · subst q
    have he : kleinSegment p p t = p := by
      apply klein_injective
      rw [klein_kleinSegment]
      module
    rw [he]
    exact hp
  obtain ⟨a, ha, _, _, hpath⟩ := kleinSegment_isometric_line p q
  let e := ha.isometryEquivOnRange
  let k (u : Set.Icc (0 : ℝ) 1) : range a := ⟨kleinSegment p q u, hpath u⟩
  have hk : Continuous k := by
    exact ((continuous_kleinSegment p).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _
  let s : Set.Icc (0 : ℝ) 1 → ℝ := fun u => e.symm (k u)
  have hs : Continuous s := e.symm.continuous.comp hk
  have he (u : Set.Icc (0 : ℝ) 1) : a (s u) = kleinSegment p q u :=
    congrArg Subtype.val (e.apply_symm_apply (k u))
  have hinj : Function.Injective s := by
    intro u v huv
    have hh := congrArg klein ((he u).symm.trans ((congrArg a huv).trans (he v)))
    rw [klein_kleinSegment, klein_kleinSegment] at hh
    have hd : klein q - klein p ≠ 0 := sub_ne_zero.mpr (fun h => hpq (klein_injective h.symm))
    have hm : ((u : ℝ) - (v : ℝ)) • (klein q - klein p) = 0 := by
      calc
        _ = ((1 - (u : ℝ)) • klein p + (u : ℝ) • klein q) -
            ((1 - (v : ℝ)) • klein p + (v : ℝ) • klein q) := by module
        _ = 0 := sub_eq_zero.mpr hh
    have hu : (u : ℝ) = v := sub_eq_zero.mp ((smul_eq_zero.mp hm).resolve_right hd)
    exact Subtype.ext hu
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have ht : s t ∈ uIcc (s t₀) (s t₁) := by
    rcases hs.strictMono_of_inj hinj with hm | hm
    · rw [uIcc_of_le (hm.monotone (show t₀ ≤ t₁ by norm_num [t₀, t₁]))]
      exact ⟨hm.monotone (show t₀ ≤ t from t.property.1),
        hm.monotone (show t ≤ t₁ from t.property.2)⟩
    · rw [uIcc_of_ge (hm.antitone (show t₀ ≤ t₁ by norm_num [t₀, t₁]))]
      exact ⟨hm.antitone (show t ≤ t₁ from t.property.2),
        hm.antitone (show t₀ ≤ t from t.property.1)⟩
  rw [← he]
  exact hconv a ha (s t₀) (s t₁)
    (by simpa only [he, t₀, kleinSegment_zero] using hp)
    (by simpa only [he, t₁, kleinSegment_one] using hq) (s t) ht

lemma convex_klein_image (C : Set ℍ) (hconv : GeodesicallyConvex C) : Convex ℝ (klein '' C) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  let t : Set.Icc (0 : ℝ) 1 := ⟨b, hb, hb1⟩
  refine ⟨kleinSegment p q t, kleinSegment_mem C hconv p q hp hq t, ?_⟩
  rw [klein_kleinSegment]
  have hab' : a = 1 - b := by linarith
  rw [hab']

/-- Dilation identities on actual points avoid any assumption about matrix powers. -/
lemma diagonal_add_action (L M : ℝ) (z : ℍ) :
    diagonal L • (diagonal M • z) = diagonal (L + M) • z := by
  apply UpperHalfPlane.ext_re_im
  · simp only [diagonal_smul, UpperHalfPlane.pos_real_re]
    rw [Real.exp_add]
    ring
  · simp only [diagonal_smul, UpperHalfPlane.pos_real_im]
    rw [Real.exp_add]
    ring

lemma diagonal_zero_action (z : ℍ) : diagonal 0 • z = z := by
  apply UpperHalfPlane.ext_re_im <;>
    simp only [diagonal_smul, UpperHalfPlane.pos_real_re, UpperHalfPlane.pos_real_im,
      Real.exp_zero, one_mul]

lemma klein_diagonal (u : ℝ) (z : ℍ) :
    klein (diagonal u • z) =
      ⟨2 * Real.exp u * z.re / (Real.exp u ^ 2 * (z.re ^ 2 + z.im ^ 2) + 1),
        (Real.exp u ^ 2 * (z.re ^ 2 + z.im ^ 2) - 1) /
          (Real.exp u ^ 2 * (z.re ^ 2 + z.im ^ 2) + 1)⟩ := by
  apply Complex.ext <;>
    simp only [klein, kleinDenom, diagonal_smul, UpperHalfPlane.pos_real_re,
      UpperHalfPlane.pos_real_im] <;> ring

lemma klein_diagonal_reciprocal (u : ℝ) (z : ℍ) :
    klein (diagonal u • z) =
      ⟨2 * Real.exp (-u) * z.re / (z.re ^ 2 + z.im ^ 2 + Real.exp (-u) ^ 2),
        (z.re ^ 2 + z.im ^ 2 - Real.exp (-u) ^ 2) /
          (z.re ^ 2 + z.im ^ 2 + Real.exp (-u) ^ 2)⟩ := by
  rw [klein_diagonal, Real.exp_neg]
  apply Complex.ext <;> simp only []
  all_goals field_simp [Real.exp_ne_zero]

private lemma tendsto_complex_parts {α : Type*} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (hr : Tendsto (fun x => (f x).re) l (𝓝 z.re))
    (hi : Tendsto (fun x => (f x).im) l (𝓝 z.im)) : Tendsto f l (𝓝 z) :=
  (Complex.equivRealProdCLM.symm.continuous.tendsto (z.re, z.im)).comp (hr.prodMk_nhds hi)

lemma tendsto_klein_diagonal_atBot (z : ℍ) :
    Tendsto (fun u : ℝ => klein (diagonal u • z)) atBot (𝓝 (-Complex.I)) := by
  have he := Real.tendsto_exp_atBot
  have hden : Tendsto (fun u : ℝ => Real.exp u ^ 2 * (z.re ^ 2 + z.im ^ 2) + 1)
      atBot (𝓝 1) := by simpa using ((he.pow 2).mul_const (z.re ^ 2 + z.im ^ 2)).add_const 1
  apply tendsto_complex_parts
  · simp only [klein_diagonal, Complex.neg_re, Complex.I_re, neg_zero]
    convert (((he.const_mul 2).mul_const z.re).div hden (by norm_num)) using 1; norm_num
  · simp only [klein_diagonal, Complex.neg_im, Complex.I_im]
    convert ((((he.pow 2).mul_const (z.re ^ 2 + z.im ^ 2)).sub_const 1).div
      hden (by norm_num)) using 1; norm_num

lemma tendsto_klein_diagonal_atTop (z : ℍ) :
    Tendsto (fun u : ℝ => klein (diagonal u • z)) atTop (𝓝 Complex.I) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hK : z.re ^ 2 + z.im ^ 2 ≠ 0 := ne_of_gt
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos))
  have hden : Tendsto (fun u : ℝ => z.re ^ 2 + z.im ^ 2 + Real.exp (-u) ^ 2)
      atTop (𝓝 (z.re ^ 2 + z.im ^ 2)) := by simpa using (he.pow 2).const_add _
  apply tendsto_complex_parts
  · simp only [klein_diagonal_reciprocal, Complex.I_re]
    convert (((he.const_mul 2).mul_const z.re).div hden hK) using 1; norm_num
  · simp only [klein_diagonal_reciprocal, Complex.I_im]
    have hnum : Tendsto (fun u : ℝ => z.re ^ 2 + z.im ^ 2 - Real.exp (-u) ^ 2)
        atTop (𝓝 (z.re ^ 2 + z.im ^ 2)) := by
      simpa using (tendsto_const_nhds.sub (he.pow 2))
    have hdiv := hnum.div hden hK
    rw [div_self hK] at hdiv
    convert hdiv using 1

lemma diagonal_nat_mem (C : Set ℍ) (L : ℝ)
    (hstep : ∀ z ∈ C, diagonal L • z ∈ C) (z : ℍ) (hz : z ∈ C) (n : ℕ) :
    diagonal ((n : ℝ) * L) • z ∈ C := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, diagonal_zero_action] using hz
  | succ n ih =>
    have h := hstep _ ih
    rw [diagonal_add_action] at h
    convert h using 1
    push_cast
    congr 1
    ring

/-- Finite orbit chords and their limit in the actual open disk force the whole axis into C. -/
lemma axis_mem_of_diagonal (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hne : C.Nonempty) (L : ℝ) (hL : 0 < L)
    (hplus : ∀ z ∈ C, diagonal L • z ∈ C)
    (hminus : ∀ z ∈ C, diagonal (-L) • z ∈ C) (t : ℝ) : axis t ∈ C := by
  obtain ⟨z, hz⟩ := hne
  let p (n : ℕ) := diagonal ((n : ℝ) * L) • z
  let m (n : ℕ) := diagonal ((n : ℝ) * (-L)) • z
  have hp (n : ℕ) : p n ∈ C := diagonal_nat_mem C L hplus z hz n
  have hm (n : ℕ) : m n ∈ C := diagonal_nat_mem C (-L) hminus z hz n
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * L) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const hL
  have hpn : Tendsto (fun n => klein (p n)) atTop (𝓝 Complex.I) :=
    (tendsto_klein_diagonal_atTop z).comp hn
  have hmn : Tendsto (fun n => klein (m n)) atTop (𝓝 (-Complex.I)) := by
    simpa only [m, mul_neg, Function.comp_def] using
      (tendsto_klein_diagonal_atBot z).comp (tendsto_neg_atTop_atBot.comp hn)
  let b := ((klein (axis t)).im + 1) / 2
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    have hi := abs_le.mp ((Complex.abs_im_le_norm (klein (axis t))).trans
      (klein_norm_lt_one (axis t)).le)
    dsimp only [b]
    constructor <;> linarith [hi.1, hi.2]
  let f (n : ℕ) : ℂ := (1 - b) • klein (m n) + b • klein (p n)
  have hf (n : ℕ) : f n ∈ klein '' C :=
    convex_klein_image C hconv ⟨m n, hm n, rfl⟩ ⟨p n, hp n, rfl⟩
      (sub_nonneg.mpr hb.2) hb.1 (by ring)
  have hfb (n : ℕ) : f n ∈ ball (0 : ℂ) 1 := by
    obtain ⟨w, _, he⟩ := hf n
    rw [← he]
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one w
  have he : (1 - b) • (-Complex.I) + b • Complex.I = klein (axis t) := by
    apply Complex.ext
    · simp [klein, axis_re]
    · simp only [Complex.add_im, Complex.smul_im, Complex.neg_im, Complex.I_im]
      dsimp only [b]
      ring
  have hlim : Tendsto f atTop (𝓝 (klein (axis t))) := by
    rw [← he]
    exact (tendsto_const_nhds.smul hmn).add (tendsto_const_nhds.smul hpn)
  let fs (n : ℕ) : ball (0 : ℂ) 1 := ⟨f n, hfb n⟩
  have hlims : Tendsto fs atTop (𝓝 (kleinHomeomorph (axis t))) :=
    tendsto_subtype_rng.mpr hlim
  have hmem : kleinHomeomorph (axis t) ∈ kleinHomeomorph '' C :=
    (kleinHomeomorph.isClosedMap C hc).mem_of_tendsto hlims (Eventually.of_forall (fun n => by
      obtain ⟨w, hw, hew⟩ := hf n
      exact ⟨w, hw, Subtype.ext hew⟩))
  obtain ⟨w, hw, hew⟩ := hmem
  exact kleinHomeomorph.injective hew ▸ hw

lemma geodesicallyConvex_smul_preimage (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (P : SL(2, ℝ)) : GeodesicallyConvex ((fun z : ℍ => P • z) ⁻¹' C) := by
  intro a ha s t hs ht r hr
  exact hconv (fun u => P • a u) ((isometry_smul ℍ P).comp ha) s t hs ht r hr

/-- Each actual hyperbolic deck element has its whole actual axis in the invariant closed domain. -/
lemma hyperbolicAxis_mem (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hne : C.Nonempty)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (t : ℝ) :
    hyperbolicAxis γ hγ t ∈ C := by
  let P := conjugator γ hγ
  let L := traceLength γ
  let D := (fun z : ℍ => P • z) ⁻¹' C
  have hDc : IsClosed D := hc.preimage (continuous_const_smul P)
  have hDconv : GeodesicallyConvex D := geodesicallyConvex_smul_preimage C hconv P
  have hDne : D.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    refine ⟨P⁻¹ • z, ?_⟩
    change P • (P⁻¹ • z) ∈ C
    simpa only [smul_inv_smul] using hz
  have hact (w : ℍ) : γ • (P • w) = P • (diagonal L • w) := by
    have hn := conjugator_spec (γ : SL(2, ℝ)) hγ
    change (γ : SL(2, ℝ)) = P * diagonal L * P⁻¹ ∨
      (γ : SL(2, ℝ)) = -(P * diagonal L * P⁻¹) at hn
    change (γ : SL(2, ℝ)) • (P • w) = _
    rcases hn with hn | hn <;> rw [hn] <;>
      simp only [neg_smul, mul_smul, inv_smul_smul]
  have hp : ∀ w ∈ D, diagonal L • w ∈ D := by
    intro w hw
    change P • (diagonal L • w) ∈ C
    rw [← hact]
    exact hInv γ (P • w) hw
  have hm : ∀ w ∈ D, diagonal (-L) • w ∈ D := by
    intro w hw
    have he : γ • (P • (diagonal (-L) • w)) = P • w := by
      rw [hact, diagonal_add_action, add_neg_cancel, diagonal_zero_action]
    have he' : P • (diagonal (-L) • w) = γ⁻¹ • (P • w) := by
      simpa only [inv_smul_smul] using congrArg (fun z : ℍ => γ⁻¹ • z) he
    change P • (diagonal (-L) • w) ∈ C
    rw [he']
    exact hInv γ⁻¹ (P • w) hw
  exact axis_mem_of_diagonal D hDc hDconv hDne L (traceLength_pos γ hγ) hp hm t

/-- No axes-in-domain premise: all original raw primitive axes are forced into the same C. -/
theorem primitiveAxis_range_subset (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hne : C.Nonempty) (u : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup Γ) univ) :
    range u.axis ⊆ C := by
  let γ := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Γ u γ hd
  rw [representedAxis_range_eq Γ u γ hg hd]
  rintro _ ⟨t, rfl⟩
  exact hyperbolicAxis_mem Γ C hInv hc hconv hne γ hg t

end WP.Geometry.HyperbolicModel.ConvexDomain
