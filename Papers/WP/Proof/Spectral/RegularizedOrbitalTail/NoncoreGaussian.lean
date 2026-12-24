import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.RepeatedCatalogue
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.OrbitalGaussian
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking

lemma summable_gaussian_shells (a : ℝ) (ha : 0<a) :
    Summable (fun j : ℕ=>((j : ℝ)+2)^2*Real.exp ((j : ℝ)+1-a*(j : ℝ)^2)) := by
  have h0:=Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0 : ℝ)<1 by norm_num)
  have h1:=Real.summable_pow_mul_exp_neg_nat_mul 1 (show (0 : ℝ)<1 by norm_num)
  have h2:=Real.summable_pow_mul_exp_neg_nat_mul 2 (show (0 : ℝ)<1 by norm_num)
  have hpoly : Summable (fun j : ℕ=>((j : ℝ)+2)^2*Real.exp (-(j : ℝ))) := by
    convert (h2.add (h1.mul_left 4)).add (h0.mul_left 4) using 1
    ext j
    simp only [pow_zero,pow_one,neg_mul,one_mul]
    ring
  have hmajor:=hpoly.mul_left (Real.exp (1+1/a))
  apply hmajor.of_nonneg_of_le (fun _=>by positivity)
  intro j
  have hsq:=sq_nonneg (a*(j : ℝ)-1)
  have hac : 0≤a*((j : ℝ)^2) - 2*(j : ℝ)+1/a := by
    apply (mul_nonneg_iff_of_pos_left ha).mp
    field_simp
    nlinarith
  have he : (j : ℝ)+1-a*(j : ℝ)^2≤(1+1/a)-(j : ℝ) := by linarith
  have hh:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (sq_nonneg ((j : ℝ)+2))
  calc
    _ ≤ ((j : ℝ)+2)^2*Real.exp ((1+1/a)-(j : ℝ)) := hh
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add];ring

/-- Exact noncore Gaussian repetition weight on the ACTUAL pair catalogue. -/
def actualNoncoreGaussianWeight (Γ : Subgroup SL(2, ℝ)) (a : ℝ)
    (p : (Classes.Primitive Γ)×ℕ) : ℝ :=
  if 2*epsilon≤Classes.length Γ p.1 then
    Classes.length Γ p.1*Real.exp (-a*(((p.2 : ℝ)+1)*Classes.length Γ p.1)^2) else 0

lemma actualNoncoreGaussianWeight_nonneg (Γ : Subgroup SL(2, ℝ)) (a : ℝ)
    (p : (Classes.Primitive Γ)×ℕ) : 0≤actualNoncoreGaussianWeight Γ a p := by
  unfold actualNoncoreGaussianWeight
  have hp:=(Classes.length_pos Γ p.1).le
  split_ifs <;>positivity

/-- The whole repeated noncore Gaussian catalogue is summable and bounded by
actual area. No counting or summability field is assumed. -/
theorem actual_noncore_gaussian_sum (a : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∀(Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (_hf : OrbitSurface.area Γ univ≠⊤),
      Summable (actualNoncoreGaussianWeight Γ a) ∧
      (∑'p,actualNoncoreGaussianWeight Γ a p)≤C*(OrbitSurface.area Γ univ).toReal := by
  classical
  obtain ⟨C,hC,hcount⟩:=actual_noncore_repetition_count_linear_exp
  let s : ℕ→ℝ:=fun j=>((j : ℝ)+2)^2*Real.exp ((j : ℝ)+1-a*(j : ℝ)^2)
  have hs : Summable s := summable_gaussian_shells a ha
  have hs0 (j : ℕ) : 0 ≤ s j := by dsimp [s];positivity
  have hts0 : 0 ≤ ∑'j,s j := tsum_nonneg hs0
  refine ⟨C*((∑'j,s j)+1),by positivity,?_⟩
  intro Γ _ _ hf
  let A : ℝ:=(OrbitSurface.area Γ univ).toReal
  let u : ((Classes.Primitive Γ)×ℕ)→ℝ:=fun p=>((p.2 : ℝ)+1)*Classes.length Γ p.1
  let ell : ((Classes.Primitive Γ)×ℕ)→ℝ:=fun p=>Classes.length Γ p.1
  have hfin (F : Finset ((Classes.Primitive Γ)×ℕ)) :
      ∑p∈F,actualNoncoreGaussianWeight Γ a p≤C*A*(∑'j,s j) := by
    let E:=F.filter (fun p=>2*epsilon≤ell p)
    let q : ((Classes.Primitive Γ)×ℕ)→ℕ:=fun p=>Nat.floor (u p)
    have hsum : ∑p∈F,actualNoncoreGaussianWeight Γ a p=
        ∑p∈E,ell p*Real.exp (-a*(u p)^2) := by
      symm
      exact Finset.sum_filter _ _
    rw [hsum,←Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem q hp)
      (fun p=>ell p*Real.exp (-a*(u p)^2))]
    have hbin (j : ℕ) :
        ∑p∈E.filter (fun p=>q p=j),ell p*Real.exp (-a*(u p)^2)≤C*A*s j := by
      let V:=E.filter (fun p=>q p=j)
      have hu0 (p : (Classes.Primitive Γ)×ℕ) : 0≤u p := by
        dsimp [u]
        exact mul_nonneg (by positivity) (Classes.length_pos Γ p.1).le
      have hlo (p : (Classes.Primitive Γ)×ℕ) (hp : p∈V) : (j : ℝ)≤u p := by
        have hq : q p=j := (Finset.mem_filter.mp hp).2
        rw [←hq]
        exact Nat.floor_le (hu0 p)
      have hhi (p : (Classes.Primitive Γ)×ℕ) (hp : p∈V) : u p<(j : ℝ)+1 := by
        have hq : q p=j := (Finset.mem_filter.mp hp).2
        rw [←hq]
        exact Nat.lt_floor_add_one (u p)
      have hell (p : (Classes.Primitive Γ)×ℕ) : ell p≤u p := by
        have hp:=Classes.length_pos Γ p.1
        dsimp [ell,u]
        nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
      have hv : V⊆actualNoncoreRepetitions Γ hf ((j : ℝ)+1) := by
        intro p hp
        apply (mem_actualNoncoreRepetitions Γ hf ((j : ℝ)+1) p.1 p.2).mpr
        have hmin:= (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).2
        exact ⟨hmin,(hhi p hp).le⟩
      have hcard : (V.card : ℝ)≤C*A*((j : ℝ)+2)*Real.exp ((j : ℝ)+1) := by
        have hh:=hcount Γ hf ((j : ℝ)+1) (by positivity)
        have hc : (V.card : ℝ)≤((actualNoncoreRepetitions Γ hf ((j : ℝ)+1)).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hv
        convert hc.trans hh using 1
        ring
      calc
        _ ≤ ∑_p∈V,((j : ℝ)+1)*Real.exp (-a*(j : ℝ)^2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hsq : (j : ℝ)^2≤(u p)^2 :=
            (sq_le_sq₀ (Nat.cast_nonneg j) (hu0 p)).mpr (hlo p hp)
          exact mul_le_mul ((hell p).trans (hhi p hp).le)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr ha.le)))
            (Real.exp_pos _).le (by positivity)
        _ = (V.card : ℝ)*(((j : ℝ)+1)*Real.exp (-a*(j : ℝ)^2)) := by
          simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤ (C*A*((j : ℝ)+2)*Real.exp ((j : ℝ)+1))*
            (((j : ℝ)+1)*Real.exp (-a*(j : ℝ)^2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ C*A*s j := by
          dsimp [s]
          have he : Real.exp ((j : ℝ)+1-a*(j : ℝ)^2)=
              Real.exp ((j : ℝ)+1)*Real.exp (-a*(j : ℝ)^2) := by
            calc
              _ = Real.exp (((j : ℝ)+1)+(-a*(j : ℝ)^2)) := by congr 1;ring
              _ = _ := Real.exp_add _ _
          rw [he]
          have hj : ((j : ℝ)+2)*((j : ℝ)+1)≤((j : ℝ)+2)^2 := by nlinarith
          have hh:=mul_le_mul_of_nonneg_left hj
            (show 0≤C*A*(Real.exp ((j : ℝ)+1)*Real.exp (-a*(j : ℝ)^2)) by positivity)
          nlinarith only [hh]
    calc
      _ ≤ ∑j∈E.image q,C*A*s j := Finset.sum_le_sum (fun j _=>hbin j)
      _ = C*A*(∑j∈E.image q,s j) := by rw [Finset.mul_sum]
      _ ≤ C*A*(∑'j,s j) := mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun j _=>hs0 j)) (by positivity)
  have hg0:=actualNoncoreGaussianWeight_nonneg Γ a
  have hg : Summable (actualNoncoreGaussianWeight Γ a) := summable_of_sum_le hg0 hfin
  refine ⟨hg,?_⟩
  have ht:=Real.tsum_le_of_sum_le hg0 hfin
  have hA : 0≤A := ENNReal.toReal_nonneg
  dsimp [A] at ht ⊢
  nlinarith

end WP.V5.Stage1.OrbitalGaussian
