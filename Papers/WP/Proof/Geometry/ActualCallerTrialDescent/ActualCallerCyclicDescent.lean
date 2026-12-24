import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualCallerWeakPeriodicity

/-! A periodic local trial descends along the ORIGINAL caller's real deck
generator, including all signed powers. Its quotient is the actual orbit
quotient of that subgroup, not a replacement product cylinder. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open Axial Axial.Classification Axial.CyclicCoordinates

theorem actualCutLiftFermiChart_zpow (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma)
    (n : ℤ) (z : ℍ) :
    actualCutLiftFermiChart Gamma c delta
      ((cutLiftGenerator Gamma c delta : SL(2, ℝ)) ^ n • z) =
      ((actualCutLiftFermiChart Gamma c delta z).1,
        (actualCutLiftFermiChart Gamma c delta z).2 + (n : ℝ)) := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Gamma u gamma hdeck
  change axialFermiChart gamma hg ((delta : SL(2, ℝ))⁻¹ •
    (((delta : SL(2, ℝ)) * (gamma : SL(2, ℝ)) * (delta : SL(2, ℝ))⁻¹) ^ n • z)) =
    ((axialFermiChart gamma hg ((delta : SL(2, ℝ))⁻¹ • z)).1,
      (axialFermiChart gamma hg ((delta : SL(2, ℝ))⁻¹ • z)).2 + (n : ℝ))
  rw [conj_zpow]
  simp only [mul_smul, inv_smul_smul]
  exact axialFermiChart_zpow gamma hg n ((delta : SL(2, ℝ))⁻¹ • z)

theorem actual_caller_cyclic_function (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma)
    (w : Plane → ℂ) (hp : cylinderPeriodic w) :
    ∃ U : OrbitSurface (Subgroup.zpowers (cutLiftGenerator Gamma c delta : SL(2, ℝ))) → ℂ,
      ∀ p : Plane, U (OrbitSurface.projection
        (Subgroup.zpowers (cutLiftGenerator Gamma c delta : SL(2, ℝ)))
          ((actualCutLiftFermiChart Gamma c delta).symm p)) = w p := by
  let eta := (cutLiftGenerator Gamma c delta : SL(2, ℝ))
  let e := actualCutLiftFermiChart Gamma c delta
  have hinv (a : Subgroup.zpowers eta) (z : ℍ) : w (e (a • z)) = w (e z) := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    change w (e ((a : SL(2, ℝ)) • z)) = _
    rw [← hn, actualCutLiftFermiChart_zpow]
    have ht : Function.Periodic (fun theta => w ((e z).1, theta)) 1 := hp (e z).1
    simpa only [mul_one] using ht.int_mul n (e z).2
  refine ⟨OrbitSurface.descend (Subgroup.zpowers eta) (fun z => w (e z)) hinv, ?_⟩
  intro p
  change w (e (e.symm p)) = w p
  rw [e.apply_symm_apply]

end WP.V5.Stage1.FermiCollar
