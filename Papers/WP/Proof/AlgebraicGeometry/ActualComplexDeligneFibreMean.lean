import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogMean
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetComparisonGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLogMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitTrace

/-! Use masses from the base atlas to average metrics on the additional marked line. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) (R : P.Pairs) {B : Q.Pairs}
    {N : ℕ} (U : P.FiniteCover N)

def baseWeight (r : Fin N) (i : Index Z) (x : Model e) : ℝ :=
  mass R (U.normalized R r) (F.onIndex i) (F.onChart i x)

theorem baseWeight_smooth (r : Fin N) (i : Index Z) :
    ContDiffOn ℝ ∞ (F.baseWeight R U r i) (Q i).coordinates.domain := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  exact ((mass_smooth R (U.normalized R r) _).contDiffAt
    ((P (F.onIndex i)).coordinates.isOpen.mem_nhds (F.mapsChart i hx))).comp x
    ((F.analytic i x hx).contDiffAt.restrict_scalars ℝ)

theorem baseWeight_invariant (r : Fin N) (a : Arrow B) (x : Model e)
    (hx : x ∈ (diagram B).overlap a) :
    F.baseWeight R U r a.i x = F.baseWeight R U r a.j (a.branch.change x) := by
  obtain ⟨G⟩ := F.exists_germ R a x hx
  obtain ⟨b,_⟩ := exists_iso_of_point G.source G.target G.left G.right
  exact mass_invariant R (U.normalized R r) G.source G.target b

theorem baseWeight_sum (i : Index Z) (x : Model e) (hx : x ∈ (Q i).coordinates.domain) :
    ∑ r, F.baseWeight R U r i x = 1 :=
  U.partition R (F.mapsChart i hx)

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} (m : Fin N → Hermitian.Metric (line B l))

def fibreMean : Hermitian.Metric (line B l) :=
  Hermitian.logMean m (F.baseWeight R U) (F.baseWeight_smooth R U)
    (F.baseWeight_invariant R U) (F.baseWeight_sum R U)

theorem fibreMean_log (i : Index Z) (x : Model e) :
    Fibre.logMetric (F.fibreMean R U m) i x =
      ∑ r, F.baseWeight R U r i x * Fibre.logMetric (m r) i x :=
  Real.log_exp _

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
