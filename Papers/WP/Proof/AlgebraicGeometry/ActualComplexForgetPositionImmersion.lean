import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionChainRule

/-! Analytic point families lifted locally through an immersed fibre. -/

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

variable {S T U W : Scheme.{0}} {x : Model e}

theorem closed_lift [IsAffine S] (f : T ⟶ S) [IsClosedImmersion f]
    {a : Model e → Point S} (ha : AnalyticPoints a x)
    (h : ∀ᶠ z in 𝓝 x, ∃ u : Point T, u ≫ f = a z) :
    ∃ b : Model e → Point T, AnalyticPoints b x ∧ ∀ᶠ z in 𝓝 x, b z ≫ f = a z := by
  classical
  let _ : Nonempty (Point T) := ⟨h.self_of_nhds.choose⟩
  let b := fun z => Classical.epsilon (fun u => u ≫ f = a z)
  have hb : ∀ᶠ z in 𝓝 x, b z ≫ f = a z := h.mono fun _ hz => Classical.epsilon_spec hz
  refine ⟨b,?_,hb⟩
  unfold AnalyticPoints RegularNear at *
  filter_upwards [ha,eventually_eventually_nhds.mpr hb] with z hz hb'
  intro s
  obtain ⟨r,hr⟩ := f.app_surjective ⊤ (isAffineOpen_top S) s
  apply (hz r).congr
  filter_upwards [hb'] with y hy
  rw [← hy,← eval_comp,RingHom.comp_apply,show f.appTop r = s from hr]

theorem immersed_lift [IsAffine W] (p : W ⟶ S) (j : T ⟶ S) [IsClosedImmersion j]
    (u : U ⟶ T) [IsOpenImmersion u] {a : Model e → Point W} (ha : AnalyticPoints a x)
    (h : ∀ᶠ z in 𝓝 x, ∃ b : Point T, a z ≫ p = b ≫ j)
    (y : Point U) (hy : a x ≫ p = y ≫ u ≫ j) :
    ∃ (V : Scheme.{0}) (_ : IsAffine V) (l : V ⟶ W) (r : V ⟶ U)
      (b : Model e → Point V), l ≫ p = r ≫ u ≫ j ∧ AnalyticPoints b x ∧
        ∀ᶠ z in 𝓝 x, b z ≫ l = a z := by
  let L := pullback.fst p j
  let R := pullback.snd p j
  obtain ⟨c,hc,he⟩ := closed_lift L ha (by
    filter_upwards [h] with z hz
    obtain ⟨b,hb⟩ := hz
    exact ⟨pullback.lift (a z) b hb,pullback.lift_fst _ _ _⟩)
  have hx : c x ≫ R = y ≫ u := by
    apply (cancel_mono j).mp
    rw [Category.assoc,← pullback.condition,← Category.assoc,
      show c x ≫ L = _ from he.self_of_nhds,hy,Category.assoc]
  let t := pullback.lift (c x) y hx
  let H := pullback.fst R u
  let K := pullback.snd R u
  obtain ⟨A,hA,ht,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := t (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨s,hs⟩ := lift_affine_open (s := t) hA ht
  let m := hA.fromSpec
  have hm : s ≫ m ≫ H = c x := by rw [← Category.assoc,hs,pullback.lift_fst]
  obtain ⟨b,hb⟩ := affine_lift (m ≫ H) hc hm
  refine ⟨_,inferInstance,m ≫ H ≫ L,m ≫ K,b,?_,hb.analytic,?_⟩
  · simp only [Category.assoc]
    rw [show L ≫ p = R ≫ j from pullback.condition,← Category.assoc H,
      show H ≫ R = K ≫ u from pullback.condition,Category.assoc]
  filter_upwards [he,hb.projects] with z hz hz'
  rw [← Category.assoc m,← Category.assoc,hz',hz]

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
