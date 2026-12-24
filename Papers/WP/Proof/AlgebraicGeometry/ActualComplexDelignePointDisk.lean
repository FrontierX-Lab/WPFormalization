import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointSmooth

/-! Actual complex parameter disks through the points of a finite
reduced zero divisor on a possibly nodal fibre. -/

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

attribute [local instance] Split.Divisor.finite Split.Divisor.reduced
  Split.Divisor.closed Split.Divisor.lft

variable (B : Split.Divisor F d) (y : B.Z)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
local notation "pt" => Split.point q B.f y
local notation "res" => openCoefficientRestriction

open Metric

theorem disk : ∃ T : Forget.Fibre.Disk q, T.point 0 = pt := by
  obtain ⟨j,hj⟩ := Split.frame_at q O B.f (frame).covers y
  have hm : B.f y ∈ dom j := by
    rw [← Split.point_value q B.f y p₀]
    exact hj (Opens.mem_top p₀)
  obtain ⟨Y,i,hi,w,hw,hs⟩ := smooth_point B y hm
  have hu : Set.range (pt) ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    exact ⟨w,hw.trans (Split.point_value q B.f y z).symm⟩
  let t := IsOpenImmersion.lift i (pt) hu
  have ht : t ≫ i = pt := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨Z,hZ,f,hf,π,hπ,b,hb,hπ'⟩ := smooth_coordinate (d := 1) (i ≫ q) t
  have ha : b ≫ (f ≫ i) ≫ q = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc,hb,ht,Split.point_ground]
  have hp : π ≫ ComplexEtale.scalar 1 = (f ≫ i) ≫ q := hπ'.trans (Category.assoc _ _ _).symm
  obtain ⟨A,_,hc,he⟩ := LocalChart.exists_at hp ha
  let u := A.read b
  let v : ℂ → Model 1 := fun z _ => u 0 + z
  have hv : v 0 = u := by
    funext a
    exact (add_zero _).trans (congrArg u (Subsingleton.elim _ _))
  have hl : Continuous v := continuous_pi fun _ => continuous_const.add continuous_id
  have hvm : v 0 ∈ A.domain := by rw [hv]; exact hc
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hl.continuousAt (x := 0)).preimage_mem_nhds (A.isOpen.mem_nhds hvm))
  let T : Forget.Fibre.Disk q := ⟨Z,hZ,f ≫ i,inferInstance,A,u 0,r,hr,fun _ h => hd h⟩
  refine ⟨T,?_⟩
  change A.point (v 0) ≫ f ≫ i = pt
  rw [hv,show A.point u = b from he,← Category.assoc,hb,ht]

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
