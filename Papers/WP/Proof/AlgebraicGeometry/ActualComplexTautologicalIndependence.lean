import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTautologicalEvaluation

/-! Joint invariance of logarithmic and marked pairings under arbitrary atlas changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


variable (R : P.Pairs) (S : Q.Pairs) (h : StableMarkedFamilyOver.chartAtlas Y)
    (k : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + n)

open Pieces

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]


variable {N M : ℕ} (U : FiniteCover P N) (V : FiniteCover Q M)

def pairing {A : DetFrames P} (t : LogConnection R A) (a : Connections R) (p : Test n) : ℝ :=
  value R U p t.firstChernQuotient (classes R a)

include h k hr in
theorem pairing_eq {A : DetFrames P} {B : DetFrames Q}
    (t : LogConnection R A) (w : LogConnection S B) (a : Connections R) (b : Connections S)
    (p : Test n) (hp : Natural p) :
    pairing R U t a p = pairing S V w b p := by
  let W := (left_full R S h k hr).push U
  let c := common R S h k hr U
  let l := commonLog R S h k hr A B U
  exact (value_eq R _ U W _ (left_full R S h k hr) p hp _ _ _ _
    (left_log R S h k hr A B t l) (left_psi R S h k hr a c)).trans
      (value_eq S _ V W _ (right_full R S h k hr) p hp _ _ _ _
        (right_log R S h k hr A B w l) (right_psi R S h k hr b c)).symm

def monomial (m : ℕ) (e : Fin n → ℕ) : Test n :=
  fun _ _ u x => u ^ m * ∏ i, x i ^ e i

theorem monomial_natural (m : ℕ) (e : Fin n → ℕ) : Natural (monomial m e) := by
  intro A B _ _ f u x
  simp only [monomial,map_mul,map_pow,map_prod]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
