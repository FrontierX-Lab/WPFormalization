import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChamberMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! Composition and orientation of genuine relative markings on one
original labelled chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.MarkedReference WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)
  (v : Vertex Γ cut)

local notation "H" => componentStabilizer Γ cut v

/-- The actual transports compose as the original based deck words.
The corresponding relative automorphisms therefore compose exactly. -/
theorem originalRelativeChamberMarking_mul
    (f₀ f₁ : MulAut (Deck Γ)) (E₀ E₁ : Vertex Γ cut ≃ Vertex Γ cut)
    (h₀ : ∀ (g : Deck Γ) (u : Vertex Γ cut), E₀ (g • u) = f₀ g • E₀ u)
    (h₁ : ∀ (g : Deck Γ) (u : Vertex Γ cut), E₁ (g • u) = f₁ g • E₁ u)
    (d₀ d₁ : Deck Γ) (hd₀ : E₀ v = d₀ • v) (hd₁ : E₁ v = d₁ • v) :
    let E := E₁.trans E₀
    let d := f₀ d₁ * d₀
    let hE : ∀ (g : Deck Γ) (u : Vertex Γ cut), E (g • u) = (f₀ * f₁) g • E u :=
      fun g u => (congrArg E₀ (h₁ g u)).trans (h₀ (f₁ g) (E₁ u))
    let hd : E v = d • v :=
      (congrArg E₀ hd₁).trans ((h₀ d₁ v).trans (by rw [hd₀,mul_smul]))
    originalRelativeChamberMarking Γ cut (f₀*f₁) E hE v d hd =
      originalRelativeChamberMarking Γ cut f₀ E₀ h₀ v d₀ hd₀ *
        originalRelativeChamberMarking Γ cut f₁ E₁ h₁ v d₁ hd₁ := by
  intro E d hE' hd
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change (f₀ d₁*d₀)⁻¹*f₀ (f₁ g.val)*(f₀ d₁*d₀) =
    d₀⁻¹*f₀ (d₁⁻¹*f₁ g.val*d₁)*d₀
  rw [map_mul,map_mul,map_inv]
  group

/-- An ambient change of basepoint restricts to the identity after
transport by that same deck element. -/
theorem originalRelativeChamberMarking_inner
    (d : Deck Γ) :
    let E : Vertex Γ cut ≃ Vertex Γ cut := MulAction.toPerm d
    let hE : ∀ (g : Deck Γ) (u : Vertex Γ cut), E (g • u) = (MulAut.conj d) g • E u :=
      fun g u => by
        change d • (g • u) = (d*g*d⁻¹) • (d • u)
        simp only [mul_smul,inv_smul_smul]
    originalRelativeChamberMarking Γ cut (MulAut.conj d) E hE v d rfl = 1 := by
  intro E hE'
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change d⁻¹*(d*g.val*d⁻¹)*d = g.val
  group

/-- The original plane marking restricts to a genuine oriented marking
of a chamber. Its peripheral condition is the intrinsic labelled one. -/
theorem originalRelativeChamberMarking_geometric_of_labels
    (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
    (hE : ∀ (g : Deck Γ) (u : Vertex Γ cut), E (g • u) = f g • E u)
    (d : Deck Γ) (hd : E v = d • v)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hDeck : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (J : Deck R.val ≃* H) (K : ℍ ≃ₜ ℍ) (hK : IsotopicToIdentity K)
    (hJ : ∀ (g : Deck R.val) (z : ℍ), K ((g : PSL2) • z) = ((J g).val : PSL2) • K z)
    (hLabel : PreservesPeripheralLabels P
      ((J.trans (originalRelativeChamberMarking Γ cut f E hE v d hd)).trans J.symm)) :
    GeometricMarkingChange P ((J.trans (originalRelativeChamberMarking Γ cut f E hE v d hd)).trans J.symm) := by
  let B : ℍ ≃ₜ ℍ := Homeomorph.smul (α := ℍ) ((d : PSL2)⁻¹)
  let T := K.trans ((F.trans B).trans K.symm)
  refine ⟨hLabel,T,plane_isotopicToIdentity_composition hK
    (plane_isotopicToIdentity_composition
      (plane_isotopicToIdentity_composition hF (psl_smul_isotopicToIdentity _))
      (plane_isotopicToIdentity_symm hK)),?_⟩
  intro g z
  let a := (originalRelativeChamberMarking Γ cut f E hE v d hd) (J g)
  have he : J (J.symm a) = a := J.apply_symm_apply _
  apply K.injective
  change K (K.symm ((d : PSL2)⁻¹ • F (K ((g : PSL2) • z)))) =
    K ((J.symm a : PSL2) • K.symm ((d : PSL2)⁻¹ • F (K z)))
  rw [K.apply_symm_apply,hJ g z,hJ (J.symm a),K.apply_symm_apply,he,hDeck]
  change (d : PSL2)⁻¹ • ((f (J g).val : PSL2) • F (K z)) =
    (((d : PSL2)⁻¹ * (f (J g).val : PSL2) * (d : PSL2))) • ((d : PSL2)⁻¹ • F (K z))
  simp only [mul_smul,smul_inv_smul]

end WP.V5.Local.CutTree
