import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointEquation

/-! On an affine open isolating a zero of the split divisor the
actual coefficient is a regular parameter. One can shrink further
to an integral neighbourhood without changing the coefficient. -/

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

theorem principal {V : (X).Opens} (hV : IsAffineOpen V) (hv : V ≤ dom j)
    (h : ∀ z : B.Z, B.f z ∈ V → z = y) :
    RingHom.ker ((pt).app V).hom = Ideal.span {res hv (B.sectionValue.val j)} := by
  let W : (X).affineOpens := ⟨dom j,Split.frame_affine F j⟩
  let Z : (X).affineOpens := ⟨V,hV⟩
  have hk : (B.f).ker.ideal W = Ideal.span {B.sectionValue.val j} := by
    rw [Scheme.Hom.ker_apply]
    ext b
    rw [RingHom.mem_ker,Ideal.mem_span_singleton]
    exact B.equation.kernel j b
  have he : (B.f).ker.ideal Z = Ideal.span {res hv (B.sectionValue.val j)} := by
    rw [← (B.f).ker.map_ideal (show Z ≤ W from hv),hk,Ideal.map_span,Set.image_singleton]
    rfl
  rw [← single B y h]
  rw [Scheme.Hom.ker_apply] at he
  exact he

theorem parameter (hj : B.f y ∈ dom j) :
    ∃ (V : (X).Opens) (_ : IsAffineOpen V) (_ : B.f y ∈ V) (_ : IsDomain Γ(X,V))
      (hv : V ≤ dom j), IsRegular (res hv (B.sectionValue.val j)) ∧
      RingHom.ker ((pt).app V).hom = Ideal.span {res hv (B.sectionValue.val j)} := by
  let _ := Split.stable_noetherian F
  obtain ⟨V,hV,hz,hv,h⟩ := isolate B y hj
  have ht : (pt) ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro a _
    change (pt) a ∈ V
    rw [Split.point_value]
    exact hz
  let _ : IsDomain Γ(ground,(pt) ⁻¹ᵁ V) := by rw [ht]; infer_instance
  let _ : IsNoetherianRing Γ(X,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  let _ : (RingHom.ker ((pt).app V).hom).IsPrime := RingHom.ker_isPrime _
  have rg (W : (X).Opens) (f : W ≤ dom j) : IsRegular (res f (B.sectionValue.val j)) :=
    isLeftRegular_iff_isRegular.mp (B.equation.cancel j W f)
  obtain ⟨a,ha,hi⟩ := Split.domain_open _ (rg V hv) (principal B y hV hv h)
  have hm := (Split.point_open F (pt) a).mpr ha
  rw [Split.point_value] at hm
  let _ := hV.isLocalization_basicOpen a
  let f := (X).basicOpen_le a
  exact ⟨_,hV.basicOpen a,hm,hi _,f.trans hv,rg _ (f.trans hv),
    principal B y (hV.basicOpen a) (f.trans hv) (fun z hz => h z (f hz))⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
