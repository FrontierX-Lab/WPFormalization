import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspGreenComplement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalParabolicGreenModel
import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic

/-! The entire original parabolic Green row as a finite sum over the
actual primitive cusp classes, with every signed repetition retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualCuspCountProof
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The range of one original cyclic deck row is precisely the
nonzero powers of its original primitive conjugacy class. -/
theorem mem_original_cyclic_deck_range_iff (γ b : Γ) :
    b ∈ Set.range (originalCyclicDeckConjugate γ) ↔
      ∃ (g : Γ) (n : ℤ), n ≠ 0 ∧ b = g*γ^n*g⁻¹ := by
  constructor
  · rintro ⟨⟨q,n⟩,rfl⟩
    exact ⟨q.out,n.val,n.property,rfl⟩
  · rintro ⟨g,n,hn,rfl⟩
    let H := Subgroup.zpowers γ
    let q : Γ ⧸ H := QuotientGroup.mk g
    have hq : (QuotientGroup.mk q.out : Γ ⧸ H) = QuotientGroup.mk g :=
      QuotientGroup.out_eq' q
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hq)
    have hg : g = q.out * γ^m := by
      rw [hm]
      group
    refine ⟨(q,⟨n,hn⟩),?_⟩
    simp only [originalCyclicDeckConjugate]
    rw [hg]
    have hc : Commute (γ^m) (γ^n) := (Commute.refl γ).zpow_zpow m n
    calc
      q.out * γ^n * q.out⁻¹ = q.out * γ^n * γ^m * (q.out*γ^m)⁻¹ := by group
      _ = q.out * (γ^m * γ^n) * (q.out*γ^m)⁻¹ := by rw [mul_assoc q.out,← hc.eq]
      _ = _ := by rw [← mul_assoc]

private theorem cusp_ranges_disjoint
    (γ δ : primitiveParabolics Γ) (P : SL(2, ℝ))
    (hForm : inFrame P γ.val = unipotent 1 ∨ inFrame P γ.val = -unipotent 1)
    (u : Γ) (hγ : u ∈ Set.range (originalCyclicDeckConjugate γ.val))
    (hδ : u ∈ Set.range (originalCyclicDeckConjugate δ.val)) :
    (Quotient.mk (parabolicCuspSetoid Γ) γ : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) δ := by
  obtain ⟨g,n,hn,he⟩ := (mem_original_cyclic_deck_range_iff γ.val u).mp hγ
  obtain ⟨j,m,_,hf⟩ := (mem_original_cyclic_deck_range_iff δ.val u).mp hδ
  let a := g⁻¹*j
  let b := a*δ.val*a⁻¹
  have hbP : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η^k ≠ b :=
    primitive_conjugate a δ.val δ.property.2.2
  have hb₁ : b ≠ 1 := by
    change (MulAut.conj a) δ.val ≠ 1
    rw [← map_one (MulAut.conj a)]
    exact (MulAut.conj a).injective.ne δ.property.1
  have hEq : b^m = γ.val^n := calc
    _ = a*δ.val^m*a⁻¹ := (map_zpow (MulAut.conj a) δ.val m).symm
    _ = g⁻¹*u*g := by rw [hf]; dsimp only [a]; group
    _ = _ := by rw [he]; group
  have hZ : b ∈ Subgroup.zpowers γ.val := by
    rw [← (original_unit_cusp_cyclic_power_data γ.val γ.property P hForm).2.1 ⟨n,hn⟩,
      Subgroup.mem_centralizer_singleton_iff,← hEq]
    exact ((Commute.refl b).zpow_right m).eq
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hZ
  apply (parabolicCuspClass_eq_iff Γ γ δ).mpr
  refine ⟨a⁻¹,?_⟩
  have hδb : δ.val = a⁻¹*b*a := by dsimp only [b]; group
  rcases primitive_zpow_exponent γ.val b hb₁ hbP k hk.symm with h | h
  · left
    rw [h,zpow_one] at hk
    rw [hδb,← hk,inv_inv]
  · right
    rw [h,zpow_neg_one] at hk
    rw [hδb,← hk,inv_inv]

private theorem cusp_range_contains_parabolic (γ : primitiveParabolics Γ) (P : SL(2, ℝ))
    (hFrame : inFrame P γ.val = unipotent 1 ∨ inFrame P γ.val = -unipotent 1)
    (b : Γ) (hb : b ∈ Set.range (originalCyclicDeckConjugate γ.val)) :
    (b : SL(2, ℝ)).val.IsParabolic := by
  obtain ⟨g,n,hn,rfl⟩ := (mem_original_cyclic_deck_range_iff γ.val b).mp hb
  have hPow := (original_unit_cusp_cyclic_power_data γ.val γ.property P hFrame).1
  have hne : γ.val^n ≠ (1 : Γ) := by
    rw [← zpow_zero γ.val]
    exact hPow.ne hn
  have hg : g*γ.val^n*g⁻¹ ≠ (1 : Γ) := by
    change (MulAut.conj g) (γ.val^n) ≠ 1
    rw [← map_one (MulAut.conj g)]
    exact (MulAut.conj g).injective.ne hne
  apply (sl_parabolic_iff_trace Γ _ hg).mpr
  change |Matrix.trace (((g : SL(2, ℝ)) * (γ.val : SL(2, ℝ))^n * (g : SL(2, ℝ))⁻¹)).val| = 2
  rw [trace_conjugate]
  exact abs_trace_zpow_of_signed_frame P γ.val 1 one_ne_zero hFrame n

private theorem cusp_ranges_cover_parabolic (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (hLabel : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (b : Γ) (hb : (b : SL(2, ℝ)).val.IsParabolic) :
    ∃ c, b ∈ Set.range (originalCyclicDeckConjugate (g c).val) := by
  have hne : b ≠ (1 : Γ) := by
    intro he
    subst b
    exact hb.1 ⟨1,by simp⟩
  obtain ⟨δ,m,hm,he,hTrace,hPrim,_⟩ :=
    exists_actual_parabolic_root Γ b hne (matrix_parabolic_trace (b : SL(2, ℝ)) hb)
  have hδ : δ ≠ 1 := by
    intro hh
    exact hne (by simpa only [hh,one_pow] using he)
  let d : primitiveParabolics Γ := ⟨δ,hδ,hTrace,hPrim⟩
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) d
  refine ⟨c,(mem_original_cyclic_deck_range_iff (g c).val b).mpr ?_⟩
  obtain ⟨j,hj | hj⟩ := (parabolicCuspClass_eq_iff Γ (g c) d).mp (hLabel c)
  · refine ⟨j,(m : ℤ),by exact_mod_cast hm.ne',?_⟩
    rw [zpow_natCast,he]
    change d.val^m = _
    rw [hj]
    exact (map_pow (MulAut.conj j) (g c).val m).symm
  · refine ⟨j,-(m : ℤ),by exact_mod_cast neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hm.ne'),?_⟩
    rw [zpow_neg,zpow_natCast,he]
    change d.val^m = _
    rw [hj,← inv_pow]
    exact (map_pow (MulAut.conj j) (g c).val⁻¹ m).symm

/-- The real initial parabolic difference is exactly the finite sum of
the complete original primitive cusp rows for the chosen actual frames. -/
theorem original_parabolic_green_diagonal_primitive_cusp_sum [Fintype (ParabolicCuspClass Γ)]
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hLabel : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (z : ℍ) :
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    originalParabolicGreenDiagonal Γ r z - originalParabolicGreenDiagonal Γ w z =
      ∑ c : ParabolicCuspClass Γ, ∑' d : Set.range (originalCyclicDeckConjugate (g c).val),
        K (dist z (d.val • z)) := by
  classical
  intro K
  let X := Σ c : ParabolicCuspClass Γ, Set.range (originalCyclicDeckConjugate (g c).val)
  let Y := {b : Γ // (b : SL(2, ℝ)).val.IsParabolic}
  let u (x : X) : Y := ⟨x.2.val,cusp_range_contains_parabolic (g x.1) (P x.1)
    (hFrame x.1) x.2.val x.2.property⟩
  have hu : Function.Bijective u := by
    constructor
    · rintro ⟨c,b⟩ ⟨d,e⟩ h
      have he : b.val = e.val := congrArg Subtype.val h
      have hc := cusp_ranges_disjoint (g c) (g d) (P c) (hFrame c) b.val b.property
        (he.symm ▸ e.property)
      rw [hLabel,hLabel] at hc
      subst d
      exact congrArg (Sigma.mk c) (Subtype.ext he)
    · intro b
      obtain ⟨c,hc⟩ := cusp_ranges_cover_parabolic g hLabel b.val b.property
      exact ⟨⟨c,⟨b.val,hc⟩⟩,Subtype.ext rfl⟩
  let e := Equiv.ofBijective u hu
  let R (v : ℝ) (b : Γ) := (freeHyperbolicGreenProfile (v : ℂ) (dist z (b • z))).re
  have hR (v : ℝ) (hv : 1 < v) : Summable (R v) :=
    (actual_free_green_lift_abs_summable Γ v hv z z).of_norm_bounded
      (fun _ => Complex.abs_re_le_norm _)
  have hY : Summable (fun b : Y => K (dist z (b.val • z))) :=
    ((hR r hr).sub (hR w hw)).subtype _
  have hX : Summable (fun x : X => K (dist z (x.2.val • z))) :=
    e.summable_iff.mpr hY
  change (∑' b : Y, R r b.val) - (∑' b : Y, R w b.val) = _
  have hYr : Summable (fun b : Y => R r b.val) := (hR r hr).subtype _
  have hYw : Summable (fun b : Y => R w b.val) := (hR w hw).subtype _
  calc
    _ = ∑' b : Y, K (dist z (b.val • z)) := (hYr.tsum_sub hYw).symm
    _ = ∑' x : X, K (dist z (x.2.val • z)) := (e.tsum_eq _).symm
    _ = _ := by rw [hX.tsum_sigma,tsum_fintype]

end WP.V5.Spectral.SchulzeExact
