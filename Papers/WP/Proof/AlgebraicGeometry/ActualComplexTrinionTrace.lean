import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFundamentalIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionArbitraryBase

/-! The three-pointed rational orbit and the value of its stabilizer-normalized trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {ι : Type} {Y : ι → Family 0 3}

namespace Pieces
variable {P : Pieces Y 0}

@[instance_reducible]
private def trinionUnique (F G : StableMarkedCurveFamily ground 0 3) : Unique (F ⟶ G) := by
  let a := actualStableTrinion_isTerminal (𝟙 ground)
  exact ⟨⟨a.from F ≫ inv (a.from G)⟩, fun _ => (cancel_mono (a.from G)).mp (a.hom_ext _ _)⟩

theorem trinion_compact (P : Pieces Y 0) : CompactSpace P.Orbits := by
  have : Subsingleton P.Orbits := by
    constructor
    intro p q
    obtain ⟨x,rfl⟩ := P.orbit_surjective p
    obtain ⟨y,rfl⟩ := P.orbit_surjective q
    exact (P.orbit_eq x y).mpr ⟨(trinionUnique _ _).default⟩
  exact ⟨Set.finite_univ.isCompact⟩

variable (R : P.Pairs)

theorem mass_trinion (u : Cutoff P) (i : Index Y) :
    mass R u i (P i).x = u.weight 0 := by
  rw [mass_sheets R u (P i).mem]
  have he (y : Model 0) : y = 0 := Subsingleton.elim _ _
  by_cases h : 0 ∈ u.support
  · let a : P.Sheets i u.target (P i).x u.support :=
      ⟨⟨0,h⟩,(trinionUnique _ _).default⟩
    have hsub : Subsingleton (P.Sheets i u.target (P i).x u.support) := by
      constructor
      rintro ⟨y,b⟩ ⟨z,c⟩
      obtain rfl : y = z := Subsingleton.elim _ _
      have hb : b = c := (trinionUnique _ _).uniq b |>.trans ((trinionUnique _ _).uniq c).symm
      rw [hb]
    exact finsum_eq_single _ a (fun b hne => (hne (hsub.elim b a)).elim)
  · have hz : u.weight 0 = 0 := by
      by_contra hn
      exact h (u.supported _ hn)
    rw [hz]
    exact finsum_eq_zero_of_forall_eq_zero fun a => by rw [he a.1.val, hz]

open MeasureTheory

theorem FiniteCover.trinion_one {N : ℕ} (U : FiniteCover P N) (i : Index Y) :
    U.pair R (realDiagram R).quotientWedgeUnit = 1 := by
  rw [OpenSmoothChartArrows.quotientWedgeUnit, U.pair_mk R]
  refine Eq.trans ?_ (U.partition R (P i).mem)
  refine Finset.sum_congr rfl fun k _ => ?_
  let v := U.normalized R k
  let _ : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [mass_trinion, Measure.volume_pi_eq_dirac (0 : RealModel 0), integral_dirac]
  have hz : (0 : RealModel 0) ∈ (realDiagram R).chart v.target := by
    change complexify _ 0 ∈ (P v.target).coordinates.domain
    rw [Subsingleton.elim (complexify _ 0) (P v.target).x]
    exact (P v.target).mem
  change v.realWeight 0 * (realDiagram R).wedgeUnit.val v.target 0 _ = v.weight 0
  rw [(realDiagram R).wedgeUnit_apply _ hz]
  change v.weight (complexify 0 0) * 1 = v.weight 0
  rw [map_zero, mul_one]

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
