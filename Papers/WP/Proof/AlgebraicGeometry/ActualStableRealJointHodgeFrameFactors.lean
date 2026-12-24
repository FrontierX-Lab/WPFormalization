import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSheets

/-! Lift a factorization through a chart comparison to a literal restricted comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.MarkedChartSpan

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V X : Scheme.{0}} {g n : ℕ} {q : T ⟶ ground} {p : S ⟶ ground}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {C : MarkedChartSpan q p G F W} {D : MarkedChartSpan q p G F X}
    {r : W ⟶ X}

theorem Factors.turned (h : C.Factors D r) : C.flip.Factors D.flip r := by
  obtain ⟨hl,hr,z,hz,hl',hr'⟩ := h
  exact ⟨hr,hl,z,hz,hr',hl'⟩

theorem Factors.forgetRight {t : V ⟶ S}
    {A : MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t) W}
    {B : MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t) X}
    (h : A.Factors B r) : (composeRight t A).Factors (composeRight t B) r := by
  obtain ⟨hl,hr,z,hz,hl',hr'⟩ := h
  refine ⟨hl,?_,z,hz,hl',?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) hr)
  · exact (Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ pullback.fst F.prestable.projection t) hr')

theorem Factors.restrict {t : V ⟶ S} {k : W ⟶ V} {u : W ⟶ pullback D.right t}
    (h : C.Factors D (u ≫ pullback.fst D.right t))
    (hk : k ≫ t = C.right) (hu : u ≫ pullback.snd D.right t = k) :
    (C.liftRight t k hk).Factors (D.restrictRight t) u := by
  let f := pullback.fst D.right t
  obtain ⟨hl,_,z,hz,hl',hr'⟩ := h
  let w := pullback.lift z (C.projection ≫ u)
    (show z ≫ D.projection = (C.projection ≫ u) ≫ f from hz.trans (Category.assoc _ _ _).symm)
  refine ⟨(Category.assoc _ _ _).symm.trans hl,hu,w,pullback.lift_snd _ _ _,?_,?_⟩
  · change w ≫ pullback.fst D.projection f ≫ D.toLeft = C.toLeft
    unfold w
    rw [pullback.lift_fst_assoc,hl']
  · apply pullback.hom_ext
    · unfold restrictRight
      rw [Category.assoc,liftRight_fst,liftRight_fst]
      change w ≫ pullback.fst D.projection f ≫ D.toRight = C.toRight
      unfold w
      rw [pullback.lift_fst_assoc,hr']
    · unfold restrictRight
      rw [Category.assoc,liftRight_snd,liftRight_snd]
      change w ≫ pullback.snd D.projection f ≫ pullback.snd D.right t = C.projection ≫ k
      unfold w
      rw [pullback.lift_snd_assoc,Category.assoc,hu]

end WP.AlgebraicGeometry.MarkedCurves.MarkedChartSpan
