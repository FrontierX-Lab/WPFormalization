import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshTest

/-! The valuation stalk at a smooth marking of a possibly singular stable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Moving

open TopologicalSpace

variable (F : StableMarkedCurveFamily k g n) (t : Fin n)

theorem mark_integral : IsDomain (R F t) :=
  actualSmoothAt_stalk_isDomain _ _ (actualStableMark_smoothAt_overField F t _)

theorem mark_valuation : letI := mark_integral F t; ValuationRing (R F t) := by
  let _ := mark_integral F t
  let _ := noetherian F
  let _ := stableMarked_section_isClosedImmersion F t
  have h : Set.range (mark F t) = {z F t} := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact congrArg (mark F t) (Subsingleton.elim _ _)
    rintro rfl
    exact Set.mem_range_self _
  have hz : IsClosed ({z F t} : Set F.prestable.curve) :=
    h ▸ (mark F t).isClosedEmbedding.isClosed_range
  have hp := actualSmoothAt_closedPoint_maximalIdeal_isPrincipal F.prestable.projection _ hz
    (actualStableMark_smoothAt_overField F t _)
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R F t)).out 5 2).mp hp

theorem mark_distinct : a F t ≠ (E F t).prestable.marks t := by
  obtain ⟨y, _, _, he⟩ := Jet.moving F t
  exact fun h => he (congrArg (y ≫ ·) h)

end Moving

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
