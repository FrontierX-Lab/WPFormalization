import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Complex
namespace WP.V5.Spectral.WeakRealForm

/-- The real part of an actual function subspace, before any basis choice. -/
def reLinear {M : Type*} (S : Submodule ℂ (M→ℂ)) : S→ₗ[ℝ](M→ℝ) where
  toFun f x := (f.val x).re
  map_add' f g := by ext x;simp
  map_smul' a f := by ext x;simp

def realPartSpace {M : Type*} (S : Submodule ℂ (M→ℂ)) : Submodule ℝ (M→ℝ) :=
  LinearMap.range (reLinear S)

/-- Conjugation invariance supplies the actual real-valued representative
inside the ORIGINAL complex space. It is not assumed for arbitrary spaces. -/
theorem real_cast_mem {M : Type*} (S : Submodule ℂ (M→ℂ))
    (hConj : ∀ f : S, (fun x=>star (f.val x))∈S) (r : realPartSpace S) :
    (fun x=>(r.val x:ℂ))∈S := by
  obtain ⟨f,hf⟩ := r.property
  have hm := S.smul_mem (2:ℂ)⁻¹ (S.add_mem f.property (hConj f))
  convert hm using 1
  ext x
  have hx := congrFun hf x
  change (r.val x:ℂ)=(2:ℂ)⁻¹*(f.val x+star (f.val x))
  rw [←hx]
  apply Complex.ext
  · simp [reLinear,Complex.mul_re]
    ring
  · simp [reLinear,Complex.mul_im]

/-- Imaginary parts are real parts of -i times the same space. -/
def imInRealPart {M : Type*} (S : Submodule ℂ (M→ℂ)) (f : S) : realPartSpace S := by
  refine ⟨fun x=>(f.val x).im,⟨(-Complex.I) • f,?_⟩⟩
  ext x
  simp [reLinear,Complex.mul_re]

/-- Both components are retained; no Re/Im orthogonality is postulated. -/
def splitLinear {M : Type*} (S : Submodule ℂ (M→ℂ)) :
    S→ₗ[ℝ](realPartSpace S×realPartSpace S) where
  toFun f := (⟨reLinear S f,⟨f,rfl⟩⟩,imInRealPart S f)
  map_add' f g := by apply Prod.ext <;> apply Subtype.ext <;> ext x <;> simp [reLinear,imInRealPart]
  map_smul' a f := by apply Prod.ext <;> apply Subtype.ext <;> ext x <;> simp [reLinear,imInRealPart]

/-- The actual complex space is recovered from its TWO real components. -/
def realFormEquiv {M : Type*} (S : Submodule ℂ (M→ℂ))
    (hConj : ∀ f : S, (fun x=>star (f.val x))∈S) :
    S≃ₗ[ℝ](realPartSpace S×realPartSpace S) where
  toLinearMap := splitLinear S
  invFun r := ⟨(fun x=>(r.1.val x:ℂ)+Complex.I*(r.2.val x:ℂ)),by
    exact S.add_mem (real_cast_mem S hConj r.1)
      (S.smul_mem Complex.I (real_cast_mem S hConj r.2))⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    change ((f.val x).re:ℂ)+Complex.I*((f.val x).im:ℂ)=f.val x
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (f.val x)
  right_inv r := by
    apply Prod.ext <;> apply Subtype.ext <;> ext x <;>
      simp [splitLinear,reLinear,imInRealPart,Complex.mul_re,Complex.mul_im]

/-- The fixed real form has EXACTLY the original complex multiplicity. -/
theorem real_form_finrank {M : Type*} (S : Submodule ℂ (M→ℂ))
    [FiniteDimensional ℂ S]
    (hConj : ∀ f : S, (fun x=>star (f.val x))∈S) :
    Module.finrank ℝ (realPartSpace S)=Module.finrank ℂ S := by
  let e := realFormEquiv S hConj
  let : FiniteDimensional ℝ (realPartSpace S) := (reLinear S).finiteDimensional_range
  have hd := e.finrank_eq
  rw [Module.finrank_prod] at hd
  have ht := Module.finrank_mul_finrank ℝ ℂ S
  simp only [Complex.finrank_real_complex] at ht
  omega

end WP.V5.Spectral.WeakRealForm
