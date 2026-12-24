import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Mathlib.LinearAlgebra.Pi

noncomputable section
namespace WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral Set

lemma huangTest_zero : HuangTest (0 : ℝ → ℝ) 0 0 := by
  refine ⟨le_rfl,le_rfl,measurable_const,?_,?_,?_⟩ <;> simp [Function.Even]

lemma huangTest_add {f h : ℝ → ℝ} {T U B D : ℝ}
    (hf : HuangTest f T B) (hh : HuangTest h U D) :
    HuangTest (f+h) (max T U) (B+D) := by
  rcases hf with ⟨hT,hB,hf,hef,hfb,hfs⟩
  rcases hh with ⟨hU,hD,hh,heh,hhb,hhs⟩
  refine ⟨hT.trans (le_max_left _ _),add_nonneg hB hD,hf.add hh,?_,?_,?_⟩
  · intro x
    change f (-x)+h (-x)=f x+h x
    rw [hef,heh]
  · intro x
    exact (abs_add_le _ _).trans (add_le_add (hfb x) (hhb x))
  · intro x hx
    change f x+h x=0
    rw [hfs x ((le_max_left _ _).trans_lt hx),hhs x ((le_max_right _ _).trans_lt hx),add_zero]

lemma huangTest_smul (c : ℝ) {f : ℝ → ℝ} {T B : ℝ} (hf : HuangTest f T B) :
    HuangTest (c • f) T (|c| * B) := by
  rcases hf with ⟨hT,hB,hf,hef,hfb,hfs⟩
  refine ⟨hT,mul_nonneg (abs_nonneg _) hB,hf.const_mul c,?_,?_,?_⟩
  · intro x
    change c*f (-x)=c*f x
    rw [hef]
  · intro x
    change |c*f x| ≤ |c| * B
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfb x) (abs_nonneg c)
  · intro x hx
    change c*f x=0
    rw [hfs x hx,mul_zero]

lemma huangTest_mono {f : ℝ → ℝ} {T U B : ℝ} (hf : HuangTest f T B) (hTU : T ≤ U) :
    HuangTest f U B := by
  rcases hf with ⟨hT,hB,hf,hef,hfb,hfs⟩
  exact ⟨hT.trans hTU,hB,hf,hef,hfb,fun x hx => hfs x (hTU.trans_lt hx)⟩

lemma huangTest_bound_mono {f : ℝ → ℝ} {T B D : ℝ} (hf : HuangTest f T B) (hBD : B ≤ D) :
    HuangTest f T D := by
  rcases hf with ⟨hT,hB,hf,hef,hfb,hfs⟩
  exact ⟨hT,hB.trans hBD,hf,hef,fun x => (hfb x).trans hBD,hfs⟩

lemma huangTest_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (B : ι → ℝ) (T : ℝ) (hT : 0 ≤ T) (hf : ∀ i ∈ s,HuangTest (f i) T (B i)) :
    HuangTest (∑i∈s,f i) T (∑i∈s,B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using huangTest_mono huangTest_zero hT
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha,max_self] using huangTest_add hfa hfs

/-- The actual supported bounded even Borel test functions, closed under real
linear combinations. No orbital bound or asymptotic conclusion is a field. -/
def huangTestSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ T B : ℝ,HuangTest f T B}
  zero_mem' := ⟨0,0,huangTest_zero⟩
  add_mem' := by
    rintro f h ⟨T,B,hf⟩ ⟨U,D,hh⟩
    exact ⟨max T U,B+D,huangTest_add hf hh⟩
  smul_mem' := by
    rintro c f ⟨T,B,hf⟩
    exact ⟨T,|c| * B,huangTest_smul c hf⟩

abbrev HuangTestSpace := ↥huangTestSpace

def testCutoff (f : HuangTestSpace) : ℝ := Classical.choose f.property
def testAmplitude (f : HuangTestSpace) : ℝ :=
  Classical.choose (Classical.choose_spec f.property)

lemma test_valid (f : HuangTestSpace) : HuangTest f (testCutoff f) (testAmplitude f) :=
  Classical.choose_spec (Classical.choose_spec f.property)

def ofHuangTest (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) : HuangTestSpace :=
  ⟨f,T,B,hf⟩

end WP.V5.Spectral.CriticalCountProof
