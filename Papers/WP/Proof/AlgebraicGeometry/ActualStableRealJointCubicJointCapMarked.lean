import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapEqual

/-! On the common marked atlas the relabelling sends each marked cotangent class to its label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Transfer

variable {d k : ℕ} {ι : Type} {Y : ι → Family g n}
    [∀ i, LocallyOfFiniteType (Y i).ground] {P : Pieces Y d}
    (R : P.Pairs) (ha : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))

local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R
local notation "D₂" => realDiagram (Relabel.pairs σ R ha hr)
local notation "I₀" => Relabel.index σ false
local notation "I₁" => Relabel.index σ true


open WP.External.TopPairing

local notation "F₀" => Relabel.inclusion σ R ha hr false
local notation "F₁" => Relabel.inclusion σ R ha hr true

theorem moved_inclusion (w : (D₂).closedForms k) :
    movedClosed R ha hr σ k ((F₁).pullbackClosed k w) = (F₀).pullbackClosed k w := by
  apply Subtype.ext
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (D).chart i
  · obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hx
    have h := hf.self_of_nhds
    have he := Transfer.transfer (Relabel.pairs σ R ha hr) w.val
      (i := (I₀) i) (j := (I₁) j) (f := id) (h := f)
      contDiffAt_id h.1 hx h.2.1 h.2.2
    rw [fderiv_id] at he
    change movedValue R ha hr σ ((F₁).pullbackForm w.val) i x =
      ((F₀).pullbackForm w.val).val i x
    rw [moved_read R ha hr σ _ hx h, (F₁).pullbackForm_apply w.val j h.2.1,
      (F₀).pullbackForm_apply w.val i hx]
    change ((w.val.val ((I₁) j) (f x)).compContinuousLinearMap
      (fderiv ℝ id (f x))).compContinuousLinearMap (fderiv ℝ f x) =
        (w.val.val ((I₀) i) x).compContinuousLinearMap (fderiv ℝ id x)
    rw [fderiv_id,fderiv_id]
    exact he.symm
  exact ((movedClosed R ha hr σ k ((F₁).pullbackClosed k w)).val.property.2.1 i x hx).trans
    (((F₀).pullbackClosed k w).val.property.2.1 i x hx).symm

theorem moved_marked {N : ℕ} (U : P.FiniteCover N) (a : Relabel.Connections R)
    (t : Fin n) :
    (D).evenCohomologyClass 1 (movedClosed R ha hr σ 2 (cotangentForm (a (σ t)))) =
      (a t).inEvenRing := by
  let C₀ := Relabel.common σ R ha hr U
  let w := cotangentForm (C₀ t)
  have he (b : Bool) :
      (D).evenCohomologyClass 1 ((Relabel.inclusion σ R ha hr b).pullbackClosed 2 w) =
        (a (Relabel.labels σ b t)).inEvenRing :=
    congrArg (DirectSum.of (D).evenClass 1) (Relabel.pullback σ R ha hr b a C₀ t)
  exact (moved_equal R ha hr σ (w := cotangentForm (a (σ t))) (he true).symm).trans
    ((congrArg ((D).evenCohomologyClass 1) (moved_inclusion R ha hr σ w)).trans (he false))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
