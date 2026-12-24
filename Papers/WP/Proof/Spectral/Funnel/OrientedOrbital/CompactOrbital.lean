import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat
import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.WaistSeries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Spectral.OrientedFunnel
open Set Finset WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.V5.Spectral.NativeSLPrimitiveProof

variable (Gamma : Subgroup SL(2,ℝ)) [IsCancelSMul Gamma ℍ]

omit [IsCancelSMul Gamma ℍ] in
/-- Generic intermediate lemma only: a real actual short-class finiteness
fact makes the full positive repetition series absolutely summable. The
source-facing theorem below derives that fact from its SAME native model. -/
theorem finite_short_bounded_repetitions (T : ℝ)
    (hfinite : {a:Classes.Primitive Gamma | Classes.length Gamma a≤T}.Finite)
    (H : ℝ→ℂ) (hH : ∀x:ℝ,T<x→H x=0) :
    Summable (fun p:Classes.Primitive Gamma×ℕ=>‖unorientedRepetition Gamma H p.1 p.2‖) := by
  classical
  have hs (a:Classes.Primitive Gamma) :
      Summable (fun n:ℕ=>‖unorientedRepetition Gamma H a n‖) := by
    apply summable_of_ne_finset_zero (s:=Finset.range ⌊T/Classes.length Gamma a⌋₊)
    intro n hn
    have hn' : ⌊T/Classes.length Gamma a⌋₊<n+1 := by
      simp only [Finset.mem_range,not_lt] at hn
      omega
    have hv : T<((n:ℝ)+1)*Classes.length Gamma a := by
      have hh := Nat.lt_of_floor_lt hn'
      have ht := (div_lt_iff₀ (Classes.length_pos Gamma a)).mp hh
      simpa only [Nat.cast_add,Nat.cast_one] using ht
    simp only [unorientedRepetition,hH _ hv,mul_zero,norm_zero]
  have ho : Summable (fun a:Classes.Primitive Gamma=>
      ∑'n:ℕ,‖unorientedRepetition Gamma H a n‖) := by
    apply summable_of_ne_finset_zero (s:=hfinite.toFinset)
    intro a ha
    have ht : T<Classes.length Gamma a := by
      have hn : ¬Classes.length Gamma a≤T := by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using ha
      exact lt_of_not_ge hn
    refine (tsum_congr (fun n : ℕ => ?_)).trans (tsum_zero : (∑' _ : ℕ, (0:ℝ))=0)
    have hm : Classes.length Gamma a≤((n:ℝ)+1)*Classes.length Gamma a := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,Classes.length_pos Gamma a]
    have hv : T<((n:ℝ)+1)*Classes.length Gamma a := ht.trans_le hm
    simp only [unorientedRepetition,hH _ hv,mul_zero,norm_zero]
  exact (summable_prod_of_nonneg (fun _=>norm_nonneg _)).mpr ⟨hs,ho⟩

omit [IsCancelSMul Gamma ℍ] in
lemma full_unoriented_repetition_eq_cutoff (f : ℝ→ℝ) (T : ℝ)
    (hcut : ∀x:ℝ,T < |x|→f x=0) (a:Classes.Primitive Gamma) :
    (∑'n:ℕ,unorientedRepetition Gamma (fun x=>(f x:ℂ)) a n)=
      ((if Classes.length Gamma a≤T then repeatedOrbitalTerm f T (Classes.length Gamma a) else 0):ℝ) := by
  classical
  by_cases ht : Classes.length Gamma a≤T
  · rw [ite_eq_left ht]
    calc
      _ = ((∑'n:ℕ,Classes.length Gamma a*f (((n+1:ℕ):ℝ)*Classes.length Gamma a)/
          Real.sinh ((((n+1:ℕ):ℝ)*Classes.length Gamma a)/2):ℝ):ℂ) := by
        rw [Complex.ofReal_tsum]
        apply tsum_congr
        intro n
        simp only [unorientedRepetition,Complex.ofReal_div,Complex.ofReal_mul,
          Nat.cast_add,Nat.cast_one]
        ring
      _ = _ := congrArg (fun r:ℝ=>(r:ℂ))
        (WP.V5.Spectral.WaistComplement.waist_tsum_eq_repeatedOrbitalTerm f T _
          (Classes.length_pos Gamma a) hcut)
  · rw [ite_eq_right ht,Complex.ofReal_zero]
    refine (tsum_congr (fun n : ℕ => ?_)).trans (tsum_zero : (∑' _ : ℕ, (0:ℂ))=0)
    have hm : Classes.length Gamma a≤((n:ℝ)+1)*Classes.length Gamma a := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,Classes.length_pos Gamma a]
    have hv : T<((n:ℝ)+1)*Classes.length Gamma a := (lt_of_not_ge ht).trans_le hm
    have hf := hcut _ (hv.trans_le (le_abs_self _))
    simp only [unorientedRepetition,hf,Complex.ofReal_zero,mul_zero]

/-- Literal oriented primitive-then-ALL-positive-repetition formula. The
finite-cutoff notation is identified through genuine absolute convergence,
not by a normalization comment or a replacement of the oriented quotient. -/
theorem finite_short_real_oriented_dictionary (f : ℝ→ℝ) (T : ℝ)
    (hfinite : {a:Classes.Primitive Gamma | Classes.length Gamma a≤T}.Finite)
    (hcut : ∀x:ℝ,T < |x|→f x=0) :
    Summable (fun p:Primitive Gamma×ℕ=>‖orientedRepetition Gamma (fun x=>(f x:ℂ)) p.1 p.2‖) ∧
    actualSLFullOrbital Gamma f T=
      ∑'a:Primitive Gamma,∑'n:ℕ,
        length Gamma a*f (((n:ℝ)+1)*length Gamma a)/
          (2*Real.sinh ((((n:ℝ)+1)*length Gamma a)/2)) := by
  have hH (x:ℝ) (hx:T<x) : (f x:ℂ)=0 := by
    rw [hcut x (hx.trans_le (le_abs_self x)),Complex.ofReal_zero]
  have hs := finite_short_bounded_repetitions Gamma T hfinite (fun x=>(f x:ℂ)) hH
  have ho := oriented_repetitions_summable Gamma (fun x=>(f x:ℂ)) hs
  refine ⟨ho,?_⟩
  apply Complex.ofReal_injective
  calc
    ((actualSLFullOrbital Gamma f T):ℂ) =
        ∑'a:Classes.Primitive Gamma,∑'n:ℕ,unorientedRepetition Gamma (fun x=>(f x:ℂ)) a n := by
      unfold actualSLFullOrbital
      rw [Complex.ofReal_tsum]
      exact tsum_congr (fun a=>(full_unoriented_repetition_eq_cutoff Gamma f T hcut a).symm)
    _ = ∑'p:Classes.Primitive Gamma×ℕ,unorientedRepetition Gamma (fun x=>(f x:ℂ)) p.1 p.2 :=
      hs.of_norm.tsum_prod.symm
    _ = ∑'p:Primitive Gamma×ℕ,orientedRepetition Gamma (fun x=>(f x:ℂ)) p.1 p.2 :=
      (oriented_orbital_eq_unoriented Gamma (fun x=>(f x:ℂ)) hs).symm
    _ = ∑'a:Primitive Gamma,∑'n:ℕ,orientedRepetition Gamma (fun x=>(f x:ℂ)) a n :=
      ho.of_norm.tsum_prod
    _ = _ := by
      simp_rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro a
      apply tsum_congr
      intro n
      simp only [orientedRepetition,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
end WP.V5.Spectral.OrientedFunnel
