import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ActualCore
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.NoncoreGaussian

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.OrbitalGaussian
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCollar
open WP.External.HyperbolicPacking WP.Task2.CoefficientsWindows

/-- The literal noncompact complex heat orbital tail on ALL actual unoriented
primitive classes and ALL positive repetitions. Absolute convergence is proved
below; 1/sinh incorporates the two orientations of 1/(2*sinh). -/
def actualHeatOrbitalTail (Γ : Subgroup SL(2, ℝ)) (chi : ℝ→ℝ) (z : ℂ) : ℂ :=
  ∑'p : (Classes.Primitive Γ)×ℕ,cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2

lemma cutoffHeatRepetition_norm_tsum_bound (ell B C c : ℝ) (hell : 0<ell)
    (hB : 2≤B) (hC : 0<C) (hc : 0<c) (chi : ℝ→ℝ)
    (hchi : ∀u : ℝ,0≤chi u ∧ chi u≤1)
    (hone : ∀u : ℝ,0≤u → u≤B → chi u=1) (z : ℂ)
    (hz : ∀u : ℝ,‖geodesicHeatKernel z u‖≤C*Real.exp (-c*u^2)) :
    Summable (fun n : ℕ=>‖cutoffHeatRepetition ell chi z n‖) ∧
      (∑'n : ℕ,‖cutoffHeatRepetition ell chi z n‖)≤
        (C/Real.sinh 1)*(Real.sqrt (Real.pi/(c/2))/2)*Real.exp (-(c/2)*B^2) := by
  obtain ⟨hs,ht⟩:=gaussian_long_repetitions c ell B hc hell (by linarith)
  have hcoef : 0≤C/Real.sinh 1 := (div_pos hC (Real.sinh_pos_iff.mpr (by norm_num))).le
  have hm:=hs.mul_left (C/Real.sinh 1)
  have hb:=cutoffHeatRepetition_norm_bound ell B C c hell hB hC chi hchi hone z hz
  have hg:=hm.of_nonneg_of_le (fun _=>norm_nonneg _) hb
  refine ⟨hg,?_⟩
  calc
    _ ≤ ∑'n : ℕ,(C/Real.sinh 1)*
        (if B≤((n : ℝ)+1)*ell then ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0) :=
      hg.tsum_le_tsum hb hm
    _ = (C/Real.sinh 1)*(∑'n : ℕ,
        if B≤((n : ℝ)+1)*ell then ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0) := tsum_mul_left
    _ ≤ _ := by
      have hh:=mul_le_mul_of_nonneg_left ht hcoef
      convert hh using 1
      ring

/-- Full actual orbital Gaussian tail, with ONE pair of constants before
all complete surfaces, every B>=2 and every admissible repetition cutoff.
This is stronger than the source's exp(-cB^2+CB) estimate. -/
theorem actual_orbital_heat_gaussian_tail (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) :
    ∃C c : ℝ,0<C ∧ 0<c ∧ ∀(Γ : Subgroup SL(2, ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (_hf : OrbitSurface.area Γ univ≠⊤)
      (B : ℝ),2≤B → ∀chi : ℝ→ℝ,(∀u : ℝ,0≤chi u ∧ chi u≤1) →
      (∀u : ℝ,0≤u → u≤B → chi u=1) → ∀z∈K,
        Summable (fun p : (Classes.Primitive Γ)×ℕ=>
          cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2) ∧
        ‖actualHeatOrbitalTail Γ chi z‖≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2) := by
  classical
  obtain ⟨C0,c0,hC0,hc0,hkernel⟩:=geodesicHeatKernel_uniform_gaussian K hK hKre
  obtain ⟨CN,hCN,hNC⟩:=actual_noncore_gaussian_sum (c0/2) (half_pos hc0)
  let k : ℝ:=C0/Real.sinh 1
  let U : ℝ:=k*(Real.sqrt (Real.pi/(c0/2))/2)
  let D : ℝ:=4/Real.cosh epsilon
  have hk : 0<k := div_pos hC0 (Real.sinh_pos_iff.mpr (by norm_num))
  have hD : 0<D := standard_collar_area_lower_pos epsilon
  have hU : 0<U := mul_pos hk (half_pos
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hc0))))
  refine ⟨U/D+k*CN,c0/2,by positivity,half_pos hc0,?_⟩
  intro Γ _ _ hf B hB chi hchi hone z hz
  let f : ((Classes.Primitive Γ)×ℕ)→ℂ:=
    fun p=>cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2
  let core : ((Classes.Primitive Γ)×ℕ)→ℝ:=
    fun p=>if p.1∈shortCoreClasses Γ hf then ‖f p‖ else 0
  let noncore : ((Classes.Primitive Γ)×ℕ)→ℝ:=
    fun p=>if p.1∈shortCoreClasses Γ hf then 0 else ‖f p‖
  have hrep (gamma : Classes.Primitive Γ) :=
    cutoffHeatRepetition_norm_tsum_bound (Classes.length Γ gamma) B C0 c0
      (Classes.length_pos Γ gamma) hB hC0 hc0 chi hchi hone z (hkernel z hz)
  have hcore0 (p : (Classes.Primitive Γ)×ℕ) : 0≤core p := by dsimp [core];split_ifs <;>positivity
  have hnoncore0 (p : (Classes.Primitive Γ)×ℕ) : 0≤noncore p := by dsimp [noncore];split_ifs <;>positivity
  have hcoresupport (gamma : Classes.Primitive Γ) (hg : gamma∉shortCoreClasses Γ hf) :
      (∑'n : ℕ,core (gamma,n))=0 := by simp only [core,ite_eq_right hg,tsum_zero]
  have hcs : Summable core := (summable_prod_of_nonneg hcore0).mpr ⟨by
      intro gamma
      by_cases hg : gamma∈shortCoreClasses Γ hf
      · simpa only [core,ite_eq_left hg] using (hrep gamma).1
      · simp only [core,ite_eq_right hg,summable_zero],
    summable_of_ne_finset_zero hcoresupport⟩
  have hct : (∑'p,core p)≤(U/D)*(OrbitSurface.area Γ univ).toReal*Real.exp (-(c0/2)*B^2) := by
    have hcard : ((shortCoreClasses Γ hf).card : ℝ)≤(OrbitSurface.area Γ univ).toReal/D :=
      (le_div_iff₀ hD).mpr (shortCoreClasses_card_area_bound Γ hf)
    rw [hcs.tsum_prod,tsum_eq_sum hcoresupport]
    calc
      _ ≤ ∑_gamma∈shortCoreClasses Γ hf,U*Real.exp (-(c0/2)*B^2) := by
        apply Finset.sum_le_sum
        intro gamma hg
        simpa only [core,ite_eq_left hg] using (hrep gamma).2
      _ = ((shortCoreClasses Γ hf).card : ℝ)*(U*Real.exp (-(c0/2)*B^2)) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((OrbitSurface.area Γ univ).toReal/D)*(U*Real.exp (-(c0/2)*B^2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  obtain ⟨hgn,hgt⟩:=hNC Γ hf
  have hnBound (p : (Classes.Primitive Γ)×ℕ) : noncore p≤
      (k*Real.exp (-(c0/2)*B^2))*actualNoncoreGaussianWeight Γ (c0/2) p := by
    by_cases hg : p.1∈shortCoreClasses Γ hf
    · dsimp [noncore]
      rw [ite_eq_left hg]
      exact mul_nonneg (by positivity) (actualNoncoreGaussianWeight_nonneg Γ _ p)
    · have hlen : 2*epsilon≤Classes.length Γ p.1 :=
        not_lt.mp (fun h=>hg ((mem_shortCoreClasses Γ hf p.1).mpr h))
      dsimp [noncore]
      rw [ite_eq_right hg,actualNoncoreGaussianWeight,ite_eq_left hlen]
      let ell : ℝ:=Classes.length Γ p.1
      let u : ℝ:=((p.2 : ℝ)+1)*ell
      have he : 0<ell := Classes.length_pos Γ p.1
      have hu : 0≤u := by dsimp [u];positivity
      have hb:=cutoffHeatRepetition_norm_bound ell B C0 c0 he hB hC0 chi hchi hone z
        (hkernel z hz) p.2
      change ‖cutoffHeatRepetition ell chi z p.2‖≤_
      by_cases hlong : B≤u
      · rw [ite_eq_left hlong] at hb
        have hsq : B^2≤u^2 := (sq_le_sq₀ (by linarith) hu).mpr hlong
        have hexp : Real.exp (-c0*u^2)≤
            Real.exp (-(c0/2)*B^2)*Real.exp (-(c0/2)*u^2) := by
          rw [←Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hh:=mul_le_mul_of_nonneg_left hexp (mul_nonneg hk.le he.le)
        have hfinal : k*(ell*Real.exp (-c0*u^2))≤
            (k*Real.exp (-(c0/2)*B^2))*(ell*Real.exp (-(c0/2)*u^2)) := by
          nlinarith only [hh]
        exact hb.trans hfinal
      · rw [ite_eq_right hlong,mul_zero] at hb
        exact hb.trans (by positivity)
  have hmajor:=hgn.mul_left (k*Real.exp (-(c0/2)*B^2))
  have hns : Summable noncore := hmajor.of_nonneg_of_le hnoncore0 hnBound
  have hnt : (∑'p,noncore p)≤k*CN*(OrbitSurface.area Γ univ).toReal*Real.exp (-(c0/2)*B^2) := by
    calc
      _ ≤ ∑'p,(k*Real.exp (-(c0/2)*B^2))*actualNoncoreGaussianWeight Γ (c0/2) p :=
        hns.tsum_le_tsum hnBound hmajor
      _ = (k*Real.exp (-(c0/2)*B^2))*(∑'p,actualNoncoreGaussianWeight Γ (c0/2) p) := tsum_mul_left
      _ ≤ (k*Real.exp (-(c0/2)*B^2))*(CN*(OrbitSurface.area Γ univ).toReal) :=
        mul_le_mul_of_nonneg_left hgt (by positivity)
      _ = _ := by ring
  have hid : (fun p=>‖f p‖)=(fun p=>core p+noncore p) := by
    funext p
    dsimp [core,noncore]
    split_ifs <;>simp only [add_zero,zero_add]
  have habs : Summable (fun p=>‖f p‖) := hid.symm ▸ hcs.add hns
  refine ⟨habs.of_norm,?_⟩
  change ‖∑'p,f p‖≤_
  calc
    _ ≤ ∑'p,‖f p‖ := norm_tsum_le_tsum_norm habs
    _ = (∑'p,core p)+(∑'p,noncore p) := by rw [hid,hcs.tsum_add hns]
    _ ≤ _ := by nlinarith only [hct,hnt]

/-- Absolute convergence identifies the literal pair sum with the source's
primitive-then-positive-repetition order. -/
lemma actualHeatOrbitalTail_eq_iterated (Γ : Subgroup SL(2, ℝ)) (chi : ℝ→ℝ) (z : ℂ)
    (h : Summable (fun p : (Classes.Primitive Γ)×ℕ=>
      cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2)) :
    actualHeatOrbitalTail Γ chi z=
      ∑'gamma : Classes.Primitive Γ,∑'n : ℕ,
        cutoffHeatRepetition (Classes.length Γ gamma) chi z n := h.tsum_prod

/-- The exact source exp(-c*B^2+C*B) majorant, with its honest supremum
and all complete actual finite-area groups. Empty K is included. The
extra source smooth/even/outer support properties of chi are unnecessary
for this estimate and may be retained by any consumer. -/
theorem regularized_orbital_tail (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) :
    ∃C c : ℝ,0<C ∧ 0<c ∧ ∀(Γ : Subgroup SL(2, ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (_hf : OrbitSurface.area Γ univ≠⊤)
      (B : ℝ),2≤B → ∀chi : ℝ→ℝ,(∀u : ℝ,0≤chi u ∧ chi u≤1) →
      (∀u : ℝ,0≤u → u≤B → chi u=1) →
        (∀z∈K,Summable (fun p : (Classes.Primitive Γ)×ℕ=>
          cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2)) ∧
        sSup ((fun z=>‖actualHeatOrbitalTail Γ chi z‖) '' K)≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2+C*B) := by
  obtain ⟨C,c,hC,hc,h⟩:=actual_orbital_heat_gaussian_tail K hK hKre
  refine ⟨C,c,hC,hc,?_⟩
  intro Γ _ _ hf B hB chi hchi hone
  refine ⟨fun z hz=>(h Γ hf B hB chi hchi hone z hz).1,?_⟩
  have hb (z : ℂ) (hz : z∈K) : ‖actualHeatOrbitalTail Γ chi z‖≤
      C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2+C*B) := by
    apply (h Γ hf B hB chi hchi hone z hz).2.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hmul : 0≤C*B := mul_nonneg hC.le (by linarith)
    linarith
  rcases K.eq_empty_or_nonempty with he | hn
  · rw [he,Set.image_empty,Real.sSup_empty]
    positivity
  · apply csSup_le (hn.image _)
    rintro _ ⟨z,hz,rfl⟩
    exact hb z hz

end WP.V5.Stage1.OrbitalGaussian
