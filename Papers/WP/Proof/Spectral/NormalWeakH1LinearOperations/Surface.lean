import Papers.WP.Proof.Spectral.NormalWeakH1LinearOperations.Distribution
import Papers.WP.Proof.Spectral.NormalWeakH1.FiniteAtlas

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Spectral.WeakLinear
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NormalWeakH1
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The original normalized components obey real addition pointwise. -/
theorem component_add (X : ProperPointedMeasured) (G : ConformalRealization X)
    (d e : ℕ→Plane→ℝ) : weakComponent X G (d+e)=weakComponent X G d+weakComponent X G e := by
  funext p
  simp only [Pi.add_apply]
  dsimp only [weakComponent]
  simp only [Pi.add_apply,add_div]

theorem component_smul (X : ProperPointedMeasured) (G : ConformalRealization X)
    (d : ℕ→Plane→ℝ) (a : ℝ) : weakComponent X G (a • d)=a • weakComponent X G d := by
  funext p
  simp only [Pi.smul_apply,smul_eq_mul]
  dsimp only [weakComponent]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Additive closure on the SAME actual measure, charts and distributional derivatives. -/
theorem surface_add (X : ProperPointedMeasured) (G : ConformalRealization X)
    {f g : X→ℝ} {dx dy ex ey : ℕ→Plane→ℝ}
    (hf : HasWeakH1Gradient X G f dx dy) (hg : HasWeakH1Gradient X G g ex ey) :
    HasWeakH1Gradient X G (f+g) (dx+ex) (dy+ey) := by
  refine ⟨hf.1.add hg.1,?_,?_,?_⟩
  · rw [component_add]
    exact hf.2.1.add hg.2.1
  · rw [component_add]
    exact hf.2.2.1.add hg.2.2.1
  · intro i
    obtain ⟨hfi,hfx,hfy,hFw⟩ := hf.2.2.2 i
    obtain ⟨hgi,hgx,hgy,hGw⟩ := hg.2.2.2 i
    refine ⟨?_,?_,?_,?_⟩
    · intro K hK hKO
      exact (hfi K hK hKO).add (hgi K hK hKO)
    · intro K hK hKO
      exact (hfx K hK hKO).add (hgx K hK hKO)
    · intro K hK hKO
      exact (hfy K hK hKO).add (hgy K hK hKO)
    · convert weak_add (coordinateDomain_open X G i) hFw hGw using 1 <;>
        funext p <;> exact Complex.ofReal_add _ _

/-- Real scalar closure does not assume any smooth representative. -/
theorem surface_smul (X : ProperPointedMeasured) (G : ConformalRealization X)
    {f : X→ℝ} {dx dy : ℕ→Plane→ℝ}
    (hf : HasWeakH1Gradient X G f dx dy) (a : ℝ) :
    HasWeakH1Gradient X G (a • f) (a • dx) (a • dy) := by
  refine ⟨hf.1.const_smul a,?_,?_,?_⟩
  · rw [component_smul]
    exact hf.2.1.const_smul a
  · rw [component_smul]
    exact hf.2.2.1.const_smul a
  · intro i
    obtain ⟨hfi,hfx,hfy,hFw⟩ := hf.2.2.2 i
    refine ⟨?_,?_,?_,?_⟩
    · intro K hK hKO
      exact (hfi K hK hKO).const_smul a
    · intro K hK hKO
      exact (hfx K hK hKO).const_smul a
    · intro K hK hKO
      exact (hfy K hK hKO).const_smul a
    · convert weak_smul hFw (a:ℂ) using 1 <;>
        funext p <;> exact Complex.ofReal_mul a _


/-- The zero representative belongs to the SAME normal H1. -/
theorem surface_zero (X : ProperPointedMeasured) (G : ConformalRealization X) :
    HasWeakH1Gradient X G (0:X→ℝ) 0 0 := by
  have h0 : weakComponent X G (0:ℕ→Plane→ℝ)=0 := by
    funext p
    dsimp only [weakComponent]
    simp only [Pi.zero_apply,zero_div]
  refine ⟨MemLp.zero,?_,?_,?_⟩
  · rw [h0]
    exact MemLp.zero
  · rw [h0]
    exact MemLp.zero
  · intro i
    refine ⟨(fun _ _ _=>MemLp.zero),(fun _ _ _=>MemLp.zero),(fun _ _ _=>MemLp.zero),?_⟩
    exact weak_zero (coordinateDomain X G i)

/-- Every finite coefficient vector has genuine distributional H1;
this is not a density, Rayleigh or source-spectrum assumption. -/
theorem surface_finset_sum {I : Type*} (s : Finset I)
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ)
    (hw : ∀ i∈s, HasWeakH1Gradient X G (f i) (dx i) (dy i)) :
    HasWeakH1Gradient X G (∑ i∈s,f i) (∑ i∈s,dx i) (∑ i∈s,dy i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using surface_zero X G
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact surface_add X G (hw i (Finset.mem_insert_self i s))
      (ih (fun j hj=>hw j (Finset.mem_insert_of_mem hj)))

theorem surface_linear_combination {I : Type*} (s : Finset I)
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ) (c : I→ℝ)
    (hw : ∀ i∈s, HasWeakH1Gradient X G (f i) (dx i) (dy i)) :
    HasWeakH1Gradient X G (∑ i∈s,c i • f i) (∑ i∈s,c i • dx i) (∑ i∈s,c i • dy i) := by
  exact surface_finset_sum s X G _ _ _ (fun i hi=>surface_smul X G (hw i hi) (c i))

end WP.V5.Spectral.WeakLinear
