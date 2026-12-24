import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapOff

/-! The collision coordinate cannot vanish on a smooth source fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable Clutch.Contract SepTree.Cutting
open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "k" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 900000 in
-- Use stability after forgetting on the actual smooth geometric fibre.
private theorem smooth_keeps (hr : 2 < 2 * g + n) (A : Family g (n + 1)) (D :
  Clutch.Contract.Drop A.family)
    (y : k ⟶ A.base) (hs : Smooth (cartesianStableFamily A.family y).prestable.projection)
    (i : Fin n) :
    y ≫ A.family.prestable.marks 0 ≫ D.c ≠ y ≫ D.old.prestable.marks i := by
  let F := cartesianStableFamily A.family y
  have ht := Submersion.good_of_smooth A.family y hs
  let U := SmoothingDensity.good A.family
  let f := fibreMap y D.c D.over_base
  have _ : IsIso f := D.isIsoOn y (by
    intro x
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    have hm : y (IsLocalRing.closedPoint ℂ) ∈ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      exact ht
    obtain ⟨a, ha⟩ := hm
    rw [← ha]
    exact Submersion.keeps hr U.ι (SmoothingDensity.good_smooth A.family) a)
  intro he
  have hm : F.prestable.marks 0 = F.prestable.marks i.succ := by
    apply (cancel_mono f).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, show f = fibreMap y D.c D.over_base from rfl,
        fibreMap_fst, ← Category.assoc, ← Category.assoc]
      have hi (j) : F.prestable.marks j ≫ pullback.fst A.family.prestable.projection y =
          y ≫ A.family.prestable.marks j :=
        cartesianMarks_fst _ y _ A.family.prestable.section_eq j
      rw [hi, hi, Category.assoc, Category.assoc, D.marks]
      exact he
    · rw [Category.assoc, Category.assoc, show f = fibreMap y D.c D.over_base from rfl,
        fibreMap_snd]
      exact (F.prestable.section_eq 0).trans (F.prestable.section_eq i.succ).symm
  apply Set.disjoint_left.mp (F.prestable.disjoint (Fin.succ_ne_zero i).symm)
    (Set.mem_range_self (IsLocalRing.closedPoint ℂ))
  exact ⟨IsLocalRing.closedPoint ℂ, congrArg (fun l : k ⟶ F.prestable.curve =>
    l (IsLocalRing.closedPoint ℂ)) hm.symm⟩

theorem section_nonzero (t : Fin n) (j : Index (families (stable_succ hr))) {x : RealModel d₀}
    (hx : x ∈ (Y₀).chart j)
    (hs : Smooth ((source hr).curve j (complexify _ x)).prestable.projection) :
    (sectionAt hr t).coord j x ≠ 0 := by
  rw [Ne, section_zero hr t j x hx]
  exact smooth_keeps hr ((source hr).family j)
    (Projection.model (stableSystem hr) (source hr) j)
    ((source hr j).coordinates.point _) hs t

theorem section_nonzero_ae (t : Fin n) (j : Index (families (stable_succ hr))) :
    ∀ᵐ x : RealModel d₀, x ∈ (Y₀).chart j → (sectionAt hr t).coord j x ≠ 0 := by
  filter_upwards [ae_curve (stable_succ hr) j] with x hx hc
  exact section_nonzero hr t j hc (hx (((select hr).choose j).inside hc))

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
