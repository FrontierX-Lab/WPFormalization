import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothMarkedPairNormalization
import Papers.WP.Proof.Geometry.MarkedParabolicPants.PositiveMatrixHyperbolicChart
import Mathlib.Analysis.Complex.Basic

/-! Real smoothness of the exact matrix actions and positive-matrix chart,
in the existing Euclidean upper-half-plane coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.V5.Spectral.FunnelPingPongProof

private def wordOfPair (X Y : SL(2,ℝ)) (L : List (Bool × Bool)) : SL(2,ℝ) :=
  (L.map (fun p => (if p.1 then X else Y) ^ (if p.2 then (1 : ℤ) else -1))).prod

private theorem pair_repr_mk (X Y : SL(2,ℝ)) (L : List (Bool × Bool)) :
    pairRepresentation X Y (FreeGroup.mk L) = wordOfPair X Y L := by
  unfold pairRepresentation wordOfPair
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  rintro ⟨b,sgn⟩ _
  cases b <;> cases sgn <;> simp

private theorem wordOfPair_smooth {I : Set ℝ} {X Y : ℝ → SL(2,ℝ)}
    (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y)
    (L : List (Bool × Bool)) :
    SmoothMatrixEntries I (fun s => wordOfPair (X s) (Y s) L) := by
  induction L with
  | nil => exact fun _ _ => contDiffOn_const
  | cons p L ih =>
    rcases p with ⟨p,q⟩
    cases p <;> cases q
    · simpa only [wordOfPair,List.map_cons,List.prod_cons,Bool.false_eq_true,↓reduceIte,zpow_neg_one]
        using hY.inv.mul ih
    · simpa only [wordOfPair,List.map_cons,List.prod_cons,Bool.false_eq_true,↓reduceIte,zpow_one]
        using hY.mul ih
    · simpa only [wordOfPair,List.map_cons,List.prod_cons,Bool.false_eq_true,↓reduceIte,zpow_neg_one]
        using hX.inv.mul ih
    · simpa only [wordOfPair,List.map_cons,List.prod_cons,Bool.false_eq_true,↓reduceIte,zpow_one]
        using hX.mul ih

theorem pairRepresentation_smooth_entries {I : Set ℝ} {X Y : ℝ → SL(2,ℝ)}
    (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y)
    (g : FreeGroup Bool) : SmoothMatrixEntries I (fun s => pairRepresentation (X s) (Y s) g) := by
  intro i j
  rw [← FreeGroup.mk_toWord (x := g)]
  simpa only [pair_repr_mk] using wordOfPair_smooth hX hY g.toWord i j

/-- The literal fractional-linear expression of the existing SL action. -/
def mobiusExpression (A : SL(2,ℝ)) (z : ℂ) : ℂ :=
  ((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * z + (A 1 1 : ℂ))

theorem mobiusExpression_on_upper (A : SL(2,ℝ)) (z : ℍ) :
    mobiusExpression A z = ↑(A • z) := by
  simpa only [mobiusExpression,Algebra.algebraMap_self_apply] using (UpperHalfPlane.coe_specialLinearGroup_apply A z).symm

theorem mobiusExpression_im_pos (A : SL(2,ℝ)) {z : ℂ} (hz : 0 < z.im) :
    0 < (mobiusExpression A z).im := by
  rw [mobiusExpression_on_upper A ⟨z,hz⟩]
  exact (A • (⟨z,hz⟩ : ℍ)).im_pos

private theorem mobius_denominator_ne_zero (A : SL(2,ℝ)) (z : ℍ) :
    (A 1 0 : ℂ) * z + (A 1 1 : ℂ) ≠ 0 := by
  exact UpperHalfPlane.denom_ne_zero A z

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth dependence of the actual Möbius action on the entries and point. -/
theorem contDiffOn_mobiusExpression {D : Set E} {A : E → SL(2,ℝ)} {z : E → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p i j) D)
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z D) (hIm : ∀ p ∈ D, 0 < (z p).im) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => mobiusExpression (A p) (z p)) D := by
  have h (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (A p i j : ℂ)) D :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp (hA i j) (mapsTo_univ _ _)
  have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (A p 0 0 : ℂ) * z p + (A p 0 1 : ℂ)) D :=
    ((h 0 0).mul hz).add (h 0 1)
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (A p 1 0 : ℂ) * z p + (A p 1 1 : ℂ)) D :=
    ((h 1 0).mul hz).add (h 1 1)
  have hne : ∀ p ∈ D, (A p 1 0 : ℂ) * z p + (A p 1 1 : ℂ) ≠ 0 := by
    intro p hp
    exact mobius_denominator_ne_zero (A p) ⟨z p,hIm p hp⟩
  have hInv : ContDiffOn ℝ (⊤ : ℕ∞) (Inv.inv : ℂ → ℂ) ({0}ᶜ : Set ℂ) :=
    contDiffOn_inv ℝ
  have hi := hInv.comp hd (fun p hp => hne p hp)
  simpa only [mobiusExpression,div_eq_mul_inv,Function.comp_apply] using hn.mul hi

def complexHyperbolicShape (z : ℂ) : RealMatrixTwo :=
  !![(z.re^2+z.im^2)/z.im,z.re/z.im;z.re/z.im,z.im⁻¹]

theorem complexHyperbolicShape_eq (z : ℍ) : complexHyperbolicShape z = hyperbolicShape z :=
  (hyperbolicShape_coeffs z).symm

theorem contDiffOn_complexHyperbolicShape_entries {D : Set E} {z : E → ℂ}
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z D) (hIm : ∀ p ∈ D, 0 < (z p).im) :
    ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => complexHyperbolicShape (z p) i j) D := by
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (z p).re) D :=
    Complex.reCLM.contDiff.contDiffOn.comp hz (mapsTo_univ _ _)
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (z p).im) D :=
    Complex.imCLM.contDiff.contDiffOn.comp hz (mapsTo_univ _ _)
  have hne := fun p hp => (hIm p hp).ne'
  intro i j
  fin_cases i <;> fin_cases j
  · exact ((hr.pow 2).add (hi.pow 2)).div hi hne
  · exact hr.div hi hne
  · exact hr.div hi hne
  · exact hi.inv hne

def complexPointOfMatrix (A : RealMatrixTwo) : ℂ :=
  ⟨A 0 1 / A 1 1,Real.sqrt A.det / A 1 1⟩

theorem complexPointOfMatrix_eq (A : RealMatrixTwo) (hA : A.PosDef) :
    complexPointOfMatrix A = ↑(pointOfPositiveMatrix A hA) := rfl

theorem contDiffOn_complexPointOfMatrix {D : Set E} {A : E → RealMatrixTwo}
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p i j) D)
    (hP : ∀ p ∈ D, (A p).PosDef) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => complexPointOfMatrix (A p)) D := by
  have hDet : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (A p).det) D := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hSqrt := hDet.sqrt (fun p hp => (hP p hp).det_pos.ne')
  have hne : ∀ p ∈ D, A p 1 1 ≠ 0 := fun p hp => (hP p hp).diag_pos.ne'
  have hReal := (hA 0 1).div (hA 1 1) hne
  have hImag := hSqrt.div (hA 1 1) hne
  have hf := Complex.ofRealCLM.contDiff.contDiffOn.comp hReal (mapsTo_univ _ _)
  have hg := Complex.ofRealCLM.contDiff.contDiffOn.comp hImag (mapsTo_univ _ _)
  have hI : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E => Complex.I) D := contDiffOn_const
  convert hf.add (hg.mul hI) using 1
  funext p
  apply Complex.ext <;> simp [complexPointOfMatrix,Function.comp_def,Pi.div_apply]

#print axioms contDiffOn_mobiusExpression
#print axioms contDiffOn_complexPointOfMatrix

end Smooth
end WP.V5.Stage1.MarkedPantsFamilyProposal
