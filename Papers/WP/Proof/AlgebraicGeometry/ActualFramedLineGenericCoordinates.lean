import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Mathlib.AlgebraicGeometry.FunctionField

/-! Generic coordinates of the actual powers of a framed line on an integral scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] {ι : Type}
  (q : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens)

private abbrev win (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev res {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op

/-- The ground field acting on the function field via the frame's actual open. -/
@[instance_reducible]
def actualFramedLineGenericGround (i : ι) [Nonempty (win O i)] :
    Algebra K X.functionField :=
  ((affineGroundConstants q (win O i) ≫ X.germToFunctionField (win O i)).hom).toAlgebra

variable (u : ∀ i j, Γ(X, O i ⊓ O j))

/-- The generic coefficient of an actual power section in the chosen frame. -/
def actualFramedLineGenericCoefficient (i : ι) [Nonempty (win O i)] (d : ℕ) :
    letI := actualFramedLineGenericGround q O i
    actualAffinePowerSections q O u d →ₗ[K] X.functionField := by
  letI := actualFramedLineGenericGround q O i
  let M := actualZariskiGluedLine O (fun a b => u a b ^ d)
  let g := X.germToFunctionField (win O i)
  refine
    { toFun := fun (s : actualAffinePowerSections q O u d) => g (s.val i)
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    change g (s.val i + t.val i) = g (s.val i) + g (t.val i)
    exact map_add g.hom _ _
  · intro r s
    have ht := affineGroundModuleSheafFunctor_smul q M ⊤ r s
    have hc := ConcreteCategory.congr_hom
      (affineGroundConstants_restrict q (show win O i ≤ ⊤ from le_top)) r
    change res (show win O i ≤ ⊤ from le_top) (affineGroundConstants q ⊤ r) =
      affineGroundConstants q (win O i) r at hc
    change g ((r • s : actualAffinePowerSections q O u d).val i) =
      g (affineGroundConstants q (win O i) r) * g (s.val i)
    rw [ht]
    change g (res (show win O i ≤ ⊤ from le_top) (affineGroundConstants q ⊤ r) * s.val i) =
      g (affineGroundConstants q (win O i) r) * g (s.val i)
    rw [hc, map_mul]

private theorem framedPowerSection_zero_of_coefficient_zero
    (hu : ∀ i j, IsUnit (u i j)) (hO : ∀ i, Nonempty (O i))
    (i : ι) (d : ℕ) (s : actualZariskiLinePowerSections O u d)
    (hs : s.val i = 0) : s = 0 := by
  apply Subtype.ext
  funext j
  change s.val j = 0
  have hpt (a : ι) : genericPoint X ∈ O a := by
    apply ((genericPoint_spec X).mem_open_set_iff (O a).isOpen).mpr
    simpa only [Set.univ_inter] using Set.nonempty_coe_sort.mp (hO a)
  let : Nonempty (overlap O i j) := ⟨⟨genericPoint X, ⟨Opens.mem_top _, hpt i, hpt j⟩⟩⟩
  let l : overlap O i j ≤ win O i := inf_le_inf_left _ inf_le_left
  let r : overlap O i j ≤ win O j := inf_le_inf_left _ inf_le_right
  let k : overlap O i j ≤ O i ⊓ O j := inf_le_right
  have eq := s.property i j
  change res l (s.val i) = res k (u i j ^ d) * res r (s.val j) at eq
  rw [hs, map_zero] at eq
  have hUnit : IsUnit (res k (u i j ^ d)) := ((hu i j).pow d).map (res k).hom
  have hzero : res r (s.val j) = 0 :=
    hUnit.mul_right_inj.mp (eq.symm.trans (mul_zero _).symm)
  apply map_injective_of_isIntegral X (homOfLE r)
  exact hzero.trans (map_zero _).symm

/-- A nonempty actual frame detects original global power sections at the generic point. -/
theorem actualFramedLineGenericCoefficient_injective
    (hu : ∀ i j, IsUnit (u i j)) (hO : ∀ j, Nonempty (O j))
    (i : ι) [Nonempty (win O i)] (d : ℕ) :
    letI := actualFramedLineGenericGround q O i
    Function.Injective (actualFramedLineGenericCoefficient q O u i d) := by
  let := actualFramedLineGenericGround q O i
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply framedPowerSection_zero_of_coefficient_zero O u hu hO i d s
  apply X.germToFunctionField_injective (win O i)
  exact hs.trans (map_zero _).symm

/-- The complete original list of independent sections yields independent
coordinates in the same function field. -/
theorem actualFramedLineGenericCoefficient_linearIndependent
    (hu : ∀ i j, IsUnit (u i j)) (hO : ∀ j, Nonempty (O j))
    (i : ι) [Nonempty (win O i)] (d : ℕ) {ι₀ : Type*}
    (b : ι₀ → actualAffinePowerSections q O u d) (hb : LinearIndependent K b) :
    letI := actualFramedLineGenericGround q O i
    LinearIndependent K (fun j => actualFramedLineGenericCoefficient q O u i d (b j)) := by
  let := actualFramedLineGenericGround q O i
  exact hb.map' (actualFramedLineGenericCoefficient q O u i d)
    (LinearMap.ker_eq_bot.mpr (actualFramedLineGenericCoefficient_injective q O u hu hO i d))

end WP.AlgebraicGeometry.MarkedCurves
