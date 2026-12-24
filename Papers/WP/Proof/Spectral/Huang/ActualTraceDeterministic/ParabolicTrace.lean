import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicTraceSupport
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.FiniteTracePartition
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

/-! The full original signed parabolic trace is the finite harmonic
coefficient times the original number of labelled width-one cusps. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : DiscreteTopology C.lift.group := C.discrete

private theorem int_abs_le_sinh_floor (k : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    |(k:ℝ)| ≤ x ↔ k ∈ Finset.Icc (-((⌊x⌋₊:ℕ):ℤ)) ((⌊x⌋₊:ℕ):ℤ) := by
  have hcast : (k.natAbs : ℝ) = |(k:ℝ)| :=
    (Int.cast_natCast k.natAbs).symm.trans
      ((congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs k)).trans Int.cast_abs)
  rw [← hcast, ← Nat.le_floor_iff hx, Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  constructor <;> intro h <;> exact_mod_cast h

set_option maxHeartbeats 3000000 in
-- The cusp trace converts the original finite translation sum to its harmonic factor.
/-- The original parabolic part of the physical trace on the common
retained quotient. The actual signed deck sum is indexed by its genuine
conjugacy classes and all widths are normalized to one. -/
theorem source_parabolic_trace_harmonic (f : ℝ → ℝ)
    (hMeas : Measurable (deriv f)) (T Y : ℝ) (hT : 0 ≤ T)
    (hY : 0 < Y) (hScale : 2 * Real.sinh (T / 2) ≤ Y)
    (hSupp : ∀ u > T, f u = 0)
    (hAbs : IntegrableOn (fun r => radialKernel f r * Real.cosh (r / 2)) (Ioi 0) volume) :
    let E := retainedSourceCuspLocus C Y
    let P := {d : C.lift.group | IsParabolicPSL (C.lift.equivalence d : PSL2)}
    let K (z : ℍ) := ∑' d : P,
      E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z) *
        radialKernel f (dist z (d.val • z))
    IntegrableOn K (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain C.lift.group, K z) =
        (n:ℝ) * (2 * ∫ r in Icc 0 T, radialKernel f r * Real.cosh (r/2) *
          ∑ k ∈ Finset.Icc 1 ⌊2*Y*Real.sinh (r/2)⌋₊, (k:ℝ)⁻¹) := by
  intro E P K
  classical
  let x := 2*Y*Real.sinh (T/2)
  let s := (Finset.Icc (-((⌊x⌋₊:ℕ):ℤ)) ((⌊x⌋₊:ℕ):ℤ)).erase 0
  let U : Finset (Fin C.atlas.count × ℤ) := Finset.univ.product s
  let R (p : Fin C.atlas.count × ℤ) : Set C.lift.group :=
    {d | ∃ g : C.lift.group, d = g*(C.atlas.generator p.1)^p.2*g⁻¹}
  let F (z : ℍ) (d : C.lift.group) := E.indicator (fun _ => (1:ℝ))
    (OrbitSurface.projection C.lift.group z) * radialKernel f (dist z (d • z))
  let V (k : ℤ) := if k = 0 then 0 else
    ∫ y in Ioc 0 Y, radialKernel f (2*Real.arsinh (|(k:ℝ)|/(2*y)))/y^2
  let J (p : Fin C.atlas.count × ℤ) (z : ℍ) := ∑' d : R p, F z d
  have hx : 0 ≤ x := mul_nonneg (by positivity)
    (Real.sinh_nonneg_iff.mpr (div_nonneg hT (by norm_num)))
  have hS (p : Fin C.atlas.count × ℤ) (hp : p ∈ U) : p.2 ≠ 0 :=
    (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
  have hClass (p : Fin C.atlas.count × ℤ) (hp : p ∈ U) : R p ⊆ P := by
    rintro d ⟨g,hg⟩
    exact (source_parabolic_labelled_iff C d).mpr ⟨p.1,g,p.2,hS p hp,hg⟩
  have hSupport (r : ℝ) (hr : T ≤ r) : radialKernel f r = 0 :=
    radialKernel_zero_outside f T hSupp hr
  have hKey (z : ℍ) (d : C.lift.group) (hd : d ∈ P) (hF : F z d ≠ 0) :
      ∃! p : {p // p ∈ U}, d ∈ R p.val := by
    have hz : OrbitSurface.projection C.lift.group z ∈ E := by
      by_contra h
      exact hF (by simp [F,indicator_of_notMem h])
    have hNZ : radialKernel f (dist z (d • z)) ≠ 0 := by
      intro h
      exact hF (by simp [F,h])
    obtain ⟨i,g,k,hk,he⟩ := (source_parabolic_labelled_iff C d).mp hd
    rw [he] at hNZ
    have hkB := source_retained_cusp_power_bound C f T Y hT hSupp i k g z hz hNZ
    have hp : (i,k) ∈ U := Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_erase.mpr ⟨hk,(int_abs_le_sinh_floor k hx).mp hkB⟩⟩
    refine ⟨⟨(i,k),hp⟩,⟨g,he⟩,?_⟩
    rintro ⟨⟨j,m⟩,hj⟩ ⟨c,hc⟩
    have ha : (g⁻¹*c)*(C.atlas.generator j)^m*(g⁻¹*c)⁻¹ = (C.atlas.generator i)^k := calc
      _ = g⁻¹*(c*(C.atlas.generator j)^m*c⁻¹)*g := by group
      _ = g⁻¹*d*g := by rw [hc]
      _ = _ := by rw [he]; group
    obtain ⟨hi,hm⟩ := source_cusp_conjugacy_key_unique C j i m k hk (g⁻¹*c) ha
    exact Subtype.ext (Prod.ext hi hm)
  have hTerms (z : ℍ) : K z = ∑ p ∈ U, J p z := by
    have hF : (Function.support (F z)).Finite :=
      (finite_bounded_deck_displacement C.lift.group z T).subset (fun d hd => by
        change dist z ((d : SL(2,ℝ)) • z) ≤ T
        apply le_of_not_gt
        intro hOut
        have hBound : T ≤ dist z (d • z) := hOut.le
        exact hd (by dsimp only [F]; rw [hSupport _ hBound,mul_zero]))
    exact tsum_eq_finite_classes (F z) hF P U R hClass (hKey z)
  have hRow (p : Fin C.atlas.count × ℤ) (hp : p ∈ U) :
      IntegrableOn (J p) (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
        (∫ z in OrbitSurface.fundamentalDomain C.lift.group, J p z) = V p.2 := by
    have h := source_parabolic_power_conjugacy_integral C f hMeas T Y hY hScale hSupp hAbs
      p.1 p.2 (hS p hp)
    have hV : V p.2 = ∫ y in Ioc 0 Y, radialKernel f
        (2*Real.arsinh (|(p.2:ℝ)|/(2*y)))/y^2 := by simp only [V,ite_eq_right (hS p hp)]
    rw [hV]
    exact h
  have hTail (k : ℤ) (hk : k ∉ s) : V k = 0 := by
    by_cases h0 : k = 0
    · simp [V,h0]
    have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast h0
    have hA : T < 2*Real.arsinh (|(k:ℝ)|/(2*Y)) := by
      by_contra! h
      have hRatio : |(k:ℝ)|/(2*Y) ≤ Real.sinh (T/2) := by
        have hp : Real.arsinh (|(k:ℝ)|/(2*Y)) ≤ T/2 := by linarith only [h]
        simpa only [Real.sinh_arsinh] using Real.sinh_le_sinh.mpr hp
      have hb := (div_le_iff₀ (show 0 < 2*Y by positivity)).mp hRatio
      apply hk
      refine Finset.mem_erase.mpr ⟨h0,(int_abs_le_sinh_floor k hx).mp ?_⟩
      exact hb.trans_eq (mul_comm _ _)
    unfold V
    rw [ite_eq_right h0, (cusp_translation_integral (radialKernel f) hY
      (abs_pos.mpr hkn) hAbs hSupport).2, Icc_eq_empty_of_lt hA, setIntegral_empty,mul_zero]
  have hSum : IntegrableOn (fun z => ∑ p ∈ U, J p z)
      (OrbitSurface.fundamentalDomain C.lift.group) volume :=
    integrable_finsetSum U (fun p hp => (hRow p hp).1)
  refine ⟨hSum.congr_fun (fun z _ => (hTerms z).symm)
    (OrbitSurface.measurable_fundamentalDomain C.lift.group), ?_⟩
  calc
    _ = ∫ z in OrbitSurface.fundamentalDomain C.lift.group, ∑ p ∈ U, J p z :=
      setIntegral_congr_fun (OrbitSurface.measurable_fundamentalDomain C.lift.group)
        (fun z _ => hTerms z)
    _ = ∑ p ∈ U, ∫ z in OrbitSurface.fundamentalDomain C.lift.group, J p z :=
      integral_finsetSum U (fun p hp => (hRow p hp).1)
    _ = ∑ p ∈ U, V p.2 := Finset.sum_congr rfl (fun p hp => (hRow p hp).2)
    _ = (n:ℝ) * (∑' k : ℤ, V k) := by
      have hCard : C.atlas.count = n := by
        simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
      change (∑ p ∈ (Finset.univ : Finset (Fin C.atlas.count)).product s, V p.2) = _
      rw [Finset.product_eq_sprod, Finset.sum_product, tsum_eq_sum hTail]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hCard,nsmul_eq_mul]
    _ = _ := congrArg (fun z : ℝ => (n:ℝ)*z)
      (cusp_integer_translation_harmonic_integral (radialKernel f) hY hAbs hSupport)

end WP.V5.AmbientSpectral
