import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSimple
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFibreView

/-! The actual source and target atlases give simple disk systems for every smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Forget ComplexEtale.Pieces
open Collision (stable_succ dimension_succ)
open WP.Geometry.Prestable Filter

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n) [Smooth C.prestable.projection]

theorem disk_system : Nonempty (Forget.Fibre.System (forget hr) C) :=
  Forget.Fibre.System.exists_at hr _ C (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))

variable {C} (S : Forget.Fibre.System (forget hr) C)
    {j : Fin (finite_base hr).choose} {x : RealModel (WP.dimension g n)}
    (h : ∀ β : (realDiagram (arrows hr)).forms 2, fibreRead hr β j x =
      (S.charts (arrows hr)).integral β *
        ((baseCover hr).normalized (comparisons hr) j).realWeight x)

def systemView : FibreView hr j x := ⟨S.size,S.cover,S.charts (arrows hr),h⟩

theorem systemView_simple (t : Fin n) : (systemView hr S h).simple hr t :=
  S.simple (arrows hr) (dimension_succ hr) (atlas hr) (atlas (stable_succ hr)) t

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
