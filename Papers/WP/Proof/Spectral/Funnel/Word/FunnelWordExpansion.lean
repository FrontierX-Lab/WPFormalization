import Papers.WP.Proof.Spectral.Funnel.Word.FunnelProjectiveInterval
import Papers.WP.Proof.Spectral.Funnel.WordDefinitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelWordProof
open Set Real WP.V5.Task2.CriticalMoving
open scoped MatrixGroups

def blockRatio (κ : ℝ) (p : ℝ×ℝ) (r : ℝ) : ℝ :=
  projectiveStep κ p.1 (projectiveStep κ p.2 r)

def blockFactor (κ : ℝ) (p : ℝ×ℝ) (r : ℝ) : ℝ :=
  -(((κ+κ⁻¹)*p.1-projectiveStep κ p.2 r)*((κ+κ⁻¹)*p.2-r))

def blockMatrix (κ : ℝ) (p : ℝ×ℝ) : SL(2,ℝ) :=
  parabolicA ((κ+κ⁻¹)*p.1)*parabolicB ((κ+κ⁻¹)*p.2)

def wordRatio (κ : ℝ) : List (ℝ×ℝ) → ℝ→ℝ :=
  List.rec id (fun p _ tail r => blockRatio κ p (tail r))

def wordFactor (κ : ℝ) : List (ℝ×ℝ) → ℝ→ℝ :=
  List.rec (fun _ => 1) (fun p xs tail r => blockFactor κ p (wordRatio κ xs r)*tail r)

def wordMatrix (κ : ℝ) (xs : List (ℝ×ℝ)) : SL(2,ℝ) :=
  (xs.map (blockMatrix κ)).prod

def wordCost (κ : ℝ) (xs : List (ℝ×ℝ)) : ℝ :=
  (xs.map (fun p => κ^2*|p.1*p.2|)).prod

lemma blockRatio_mem (κ : ℝ) (p : ℝ×ℝ) (r : ℝ) (hκ : 1<κ)
    (hp : 1≤|p.1| ∧ 1≤|p.2|) (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    blockRatio κ p r∈Icc (-κ⁻¹) κ⁻¹ :=
  projectiveStep_mem κ p.1 _ hκ hp.1 (projectiveStep_mem κ p.2 r hκ hp.2 hr)

lemma blockFactor_bound (κ : ℝ) (p : ℝ×ℝ) (r : ℝ) (hκ : 1<κ)
    (hp : 1≤|p.1| ∧ 1≤|p.2|) (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    κ^2*|p.1*p.2|≤|blockFactor κ p r| := by
  have h1:=projective_denominator_bound κ p.1 _ hκ hp.1
    (projectiveStep_mem κ p.2 r hκ hp.2 hr)
  have h2:=projective_denominator_bound κ p.2 r hκ hp.2 hr
  unfold blockFactor
  rw [abs_neg,abs_mul,abs_mul]
  have hk : 0≤κ := by linarith
  calc
    κ^2*(|p.1| *|p.2|)=(κ*|p.1|)*(κ*|p.2|) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg hk (abs_nonneg _)) (abs_nonneg _)

lemma blockMatrix_mulVec (κ : ℝ) (p : ℝ×ℝ) (r : ℝ) (hκ : 1<κ)
    (hp : 1≤|p.1| ∧ 1≤|p.2|) (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    (blockMatrix κ p).val.mulVec ![1,r]=blockFactor κ p r • ![1,blockRatio κ p r] := by
  have h2:=projective_denominator_ne_zero κ p.2 r hκ hp.2 hr
  have h1:=projective_denominator_ne_zero κ p.1 _ hκ hp.1
    (projectiveStep_mem κ p.2 r hκ hp.2 hr)
  let u := (κ+κ⁻¹)*p.1
  let v := (κ+κ⁻¹)*p.2
  change v-r≠0 at h2
  change u-(v-r)⁻¹≠0 at h1
  change (!![1,u;0,1]*!![1,0;-v,1]).mulVec ![1,r]=
    (-((u-(v-r)⁻¹)*(v-r))) • ![1,(u-(v-r)⁻¹)⁻¹]
  have he : (u-(v-r)⁻¹)*(v-r)=u*(v-r)-1 := by
    rw [sub_mul,inv_mul_cancel₀ h2]
  have hf : -((u-(v-r)⁻¹)*(v-r))*(u-(v-r)⁻¹)⁻¹=-(v-r) := by
    calc
      _ = -(v-r)*((u-(v-r)⁻¹)*(u-(v-r)⁻¹)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h1,mul_one]
  ext i
  fin_cases i
  · norm_num [Matrix.mulVec,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
    rw [he]
    ring
  · norm_num [Matrix.mulVec,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
    nlinarith [hf]

lemma wordRatio_mem (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) (r : ℝ)
    (hr : r∈Icc (-κ⁻¹) κ⁻¹) : wordRatio κ xs r∈Icc (-κ⁻¹) κ⁻¹ := by
  induction xs with
  | nil => exact hr
  | cons p xs ih =>
    exact blockRatio_mem κ p _ hκ (hxs p (by simp))
      (ih (fun p hp => hxs p (by simp [hp])))

lemma wordRatio_continuousOn (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) :
    ContinuousOn (wordRatio κ xs) (Icc (-κ⁻¹) κ⁻¹) := by
  induction xs with
  | nil => exact continuousOn_id
  | cons p xs ih =>
    have hp:=hxs p (by simp)
    have ht : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2| := fun p hp => hxs p (by simp [hp])
    exact (projectiveStep_continuousOn κ p.1 hκ hp.1).comp
      ((projectiveStep_continuousOn κ p.2 hκ hp.2).comp (ih ht)
        (fun r hr => wordRatio_mem κ xs hκ ht r hr))
      (fun r hr => projectiveStep_mem κ p.2 _ hκ hp.2 (wordRatio_mem κ xs hκ ht r hr))

lemma wordFactor_bound (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) (r : ℝ)
    (hr : r∈Icc (-κ⁻¹) κ⁻¹) : wordCost κ xs≤|wordFactor κ xs r| := by
  induction xs with
  | nil => simp [wordCost,wordFactor]
  | cons p xs ih =>
    have hp:=hxs p (by simp)
    have ht : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2| := fun p hp => hxs p (by simp [hp])
    change κ^2*|p.1*p.2| *wordCost κ xs≤|blockFactor κ p (wordRatio κ xs r)*wordFactor κ xs r|
    rw [abs_mul (blockFactor κ p (wordRatio κ xs r)) (wordFactor κ xs r)]
    exact mul_le_mul (blockFactor_bound κ p _ hκ hp (wordRatio_mem κ xs hκ ht r hr))
      (ih ht) (by
        unfold wordCost
        exact List.prod_nonneg (fun x hx => by
          obtain ⟨p,_,rfl⟩:=List.mem_map.mp hx
          positivity)) (abs_nonneg _)

lemma wordMatrix_mulVec (κ : ℝ) (xs : List (ℝ×ℝ)) (hκ : 1<κ)
    (hxs : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2|) (r : ℝ)
    (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    (wordMatrix κ xs).val.mulVec ![1,r]=wordFactor κ xs r • ![1,wordRatio κ xs r] := by
  induction xs with
  | nil => simp [wordMatrix,wordRatio,wordFactor]
  | cons p xs ih =>
    have hp:=hxs p (by simp)
    have ht : ∀ p∈xs, 1≤|p.1| ∧ 1≤|p.2| := fun p hp => hxs p (by simp [hp])
    change ((blockMatrix κ p)*(wordMatrix κ xs)).val.mulVec ![1,r]=_
    rw [Matrix.SpecialLinearGroup.coe_mul,←Matrix.mulVec_mulVec,ih ht,
      Matrix.mulVec_smul,blockMatrix_mulVec κ p _ hκ hp (wordRatio_mem κ xs hκ ht r hr),
      smul_smul]
    change (wordFactor κ xs r*blockFactor κ p (wordRatio κ xs r)) • _=
      (blockFactor κ p (wordRatio κ xs r)*wordFactor κ xs r) • _
    rw [mul_comm]
    rfl

end WP.V5.Spectral.FunnelWordProof
