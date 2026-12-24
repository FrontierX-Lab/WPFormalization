import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricPoint

/-! Exact restriction makes the labels distinct. The dimension
comparison in the shifted power then identifies all the points. -/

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

variable (A : ∀ i, Place D i)

theorem point_injective (hr : 2 < 2 * g + n) (h : Good D) :
    Function.Injective (fun i => (A i).point) := by
  intro i j he
  change (A i).point = (A j).point at he
  by_contra hij
  obtain ⟨m,hm⟩ := (A i).has_frame
  have hn : ⊤ ≤ (A j).point ⁻¹ᵁ dom m := he ▸ hm
  obtain ⟨a,ha,hs⟩ := (h.exact 2 le_rfl (by decide)).onto (fun b => if i = b then 1 else 0)
  have h₁ : D.eval i a = 1 := (congrFun hs i).trans (ite_eq_left rfl)
  have h₂ : D.eval j a = 0 := (congrFun hs j).trans (ite_eq_right hij)
  obtain ⟨t,ht,hr'⟩ := (A i).scale hm hr (e := d + 2) (by omega)
  have hu : (A i).read hm a ≠ 0 := by rw [hr' a ha,h₁,mul_one]; exact ht
  have hv : (A i).read hm = (A j).read hn := by simp only [Place.read,he]
  rw [hv] at hu
  exact (A j).nonzero hn (by omega) ha hu h₂

theorem labels (x : Triple F) (hr : 2 < 2 * g + n) (h : Good D)
    (hd : 0 < d) (he : D.eqn = B.toCut.eqn) :
    ∃ b : Fin u ≃ ↥B.Z, ∀ i, (A i).point = Split.point q B.f (b i) := by
  obtain ⟨c⟩ := h.columns x.two (m := d + 2) rfl le_rfl (by decide)
  obtain ⟨b⟩ := (B.good hr hd).columns x.two (m := d + 2) rfl le_rfl (by decide)
  have hu : u = B.count := Nat.add_left_cancel (c.frame.length_eq b.frame (Iso.refl F))
  choose k hk using fun i => (A i).lies B hd he
  have hi : Function.Injective k := by
    intro i j hij
    apply point_injective A hr h
    change (A i).point = (A j).point
    rw [hk i,hk j,hij]
  have hb : Function.Bijective k := by
    let e := (finCongr hu).trans B.index
    have hs : Function.Bijective (e.symm ∘ k) :=
      Finite.injective_iff_bijective.mp (e.symm.injective.comp hi)
    refine ⟨hi,fun z => ?_⟩
    obtain ⟨i,hi'⟩ := hs.2 (e.symm z)
    exact ⟨i,e.symm.injective hi'⟩
  exact ⟨Equiv.ofBijective k hb,hk⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
