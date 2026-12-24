import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionMotion

/-! A motion over a fixed target chart has constant projection and moving point. -/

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

namespace Position

open Jet (D red)

variable {F : StableMarkedCurveFamily k g n} {P : Pieces Y d}

theorem Moves.rigid (hr : 2 < 2 * g + n) (hY : chartAtlas Y) (j : Index Y)
    {a : D ⟶ (P.family j).base} {b : D ⟶ (P.family j).family.prestable.curve}
    (h : Moves F (P.family j) a b) :
    a = Jet.base ≫ red ≫ a ∧ b ≠ Jet.base ≫ red ≫ b := by
  let A : Family g n := ⟨k,inferInstance,𝟙 _,F⟩
  let B := P.family j
  obtain ⟨L,u,hl,hr',hu,hb,hn⟩ := h
  obtain ⟨U,⟨t⟩,_,_,_,_⟩ := exists_actualStableFiniteDiagonal
    (cartesianStableFamily A.family (pullback.fst A.ground B.ground))
    (cartesianStableFamily B.family (pullback.snd A.ground B.ground))
    (pullback.fst A.ground B.ground ≫ A.ground) hr
  let R : MarkedChartSpan A.ground B.ground A.family B.family U.left :=
    MarkedChartSpan.represented t
  have hc : R.Universal := MarkedChartSpan.represented_universal t
  obtain ⟨w,⟨h₁,h₂,r,hp,he,hf⟩,_⟩ := hc L
  let _ := P.etale hY A j R hc
  have hw := Jet.constant R.left (a := w) (b := 𝟙 _) ((h₁.trans hl).trans (Category.comp_id _).symm)
  constructor
  · rw [← hr',← h₂]
    exact (congrArg (· ≫ R.right) hw).trans (by simp only [Category.assoc])
  intro h₀
  have h₃ : u ≫ r ≫ R.projection = w := by rw [hp,← Category.assoc,hu,Category.id_comp]
  have h₄ : u ≫ r = Jet.base ≫ red ≫ u ≫ r := by
    apply R.rightCart.hom_ext
    · rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc u,hf,hb]
      exact h₀
    rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc u,h₃]
    exact hw
  apply hn
  rw [← he,← Category.assoc]
  exact (congrArg (· ≫ R.toLeft) h₄).trans (by simp only [Category.assoc])

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
