import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricLabels

/-! Analytic factorization of the selected logarithmic section in any
local frame. One can shrink the chart while preserving the unit factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

variable {i : Fin u} (A : Place D i)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
    {x : Triple F} (p b : Data x k l)

open Metric
variable (T : Forget.Fibre.Disk F.prestable.projection)

theorem Place.factor (hd : 0 < d) (he : Geometric D)
    (hp : T.point 0 = A.point) (hj : ⊤ ≤ A.point ⁻¹ᵁ dom j) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ z, coeff T j D z = z * v z := by
  obtain ⟨hz,hn⟩ := A.simple T hd he hp hj
  have h : ⊤ ≤ T.point 0 ⁻¹ᵁ dom j := hp.symm ▸ hj
  have ha := coeff_analytic T (mem_closedBall_self T.pos.le) h D
  refine ⟨dslope (coeff T j D) 0,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := ha
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  · rwa [dslope_same]
  intro z
  simpa only [hz,sub_zero,smul_eq_mul] using (sub_smul_dslope (coeff T j D) 0 z).symm

theorem disks (hr : 2 < 2 * g + n) (h : Good D) (hd : 0 < d) (he : Geometric D) :
    ∃ (A : ∀ i, Place D i) (T : Fin u → Forget.Fibre.Disk q),
      Function.Injective (fun i => (T i).point 0) ∧
      ∀ i, (T i).point 0 = (A i).point ∧
        ∀ j, ⊤ ≤ (A i).point ⁻¹ᵁ dom j →
          ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ z, coeff (T i) j D z = z * v z := by
  let P (i : Fin u) := Classical.choice (place hr h i)
  choose f hf using fun i => (P i).has_disk hd he
  refine ⟨P,f,?_,fun i => ⟨hf i,fun _ hj => (P i).factor (f i) hd he (hf i) hj⟩⟩
  rw [show (fun i => (f i).point 0) = fun i => (P i).point from funext hf]
  exact point_injective P hr h

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
