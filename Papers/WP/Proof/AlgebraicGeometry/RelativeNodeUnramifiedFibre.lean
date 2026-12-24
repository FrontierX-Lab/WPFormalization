import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The true local relative morphism is unramified in chosen coordinates if the closed-fibre map is unramified. -/

noncomputable section
set_option autoImplicit false

open Algebra IsLocalRing KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry

/-- Formal unramifiedness lifts from an actual tensor fibre to the local target along a base ideal inside its maximal ideal. -/
theorem relativeNodeFormallyUnramified_of_tensorFibre
    (P B : Type*) [CommRing P] [CommRing B] [IsLocalRing B] [Algebra P B]
    [Algebra.EssFiniteType P B] (I : Ideal P)
    (hI : I.map (algebraMap P B) ≤ maximalIdeal B)
    [Algebra.FormallyUnramified (P ⧸ I) ((P ⧸ I) ⊗[P] B)] :
    Algebra.FormallyUnramified P B := by
  let Ω := Ω[B⁄P]
  let J := I.map (algebraMap P B)
  let M : Submodule P Ω := I • ⊤
  let e := TensorProduct.quotTensorEquivQuotSMul Ω I
  let : Algebra B ((P ⧸ I) ⊗[P] B) := Algebra.TensorProduct.rightAlgebra
  let : Subsingleton ((P ⧸ I) ⊗[P] Ω) :=
    (KaehlerDifferential.tensorKaehlerEquivBase P (P ⧸ I) B ((P ⧸ I) ⊗[P] B)).toEquiv.subsingleton
  let : Subsingleton (Ω ⧸ M) := e.symm.toEquiv.subsingleton
  have hAll (x : Ω) : x ∈ (J • (⊤ : Submodule B Ω)) := by
    change x ∈ (J • (⊤ : Submodule B Ω)).restrictScalars P
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
    exact (Submodule.Quotient.mk_eq_zero (p := M)).mp (Subsingleton.elim _ _)
  have hJac : J ≤ (⊥ : Ideal B).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact hI
  have hZero : (⊤ : Submodule B Ω) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J ⊤ (Module.Finite.fg_top) (fun x _ => hAll x) hJac
  exact ⟨⟨fun x y => ((Submodule.mem_bot B).mp (hZero ▸ (show x ∈ (⊤ : Submodule B Ω) from trivial))).trans
    ((Submodule.mem_bot B).mp (hZero ▸ (show y ∈ (⊤ : Submodule B Ω) from trivial))).symm⟩⟩

end WP.AlgebraicGeometry
