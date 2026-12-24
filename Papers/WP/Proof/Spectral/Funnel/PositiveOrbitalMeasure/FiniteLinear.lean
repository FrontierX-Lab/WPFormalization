import Papers.WP.Proof.Spectral.Funnel.PositiveOrbitalMeasure.Objects

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.PositiveOrbital
open Set Finset WP WP.External WP.V5.Spectral WP.V5.Spectral.OrientedFunnel
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped MatrixGroups UpperHalfPlane

lemma actual_sl_finite_sum (Gamma : Subgroup SL(2,ℝ)) (T : ℝ)
    (hfinite : {a:Classes.Primitive Gamma | Classes.length Gamma a≤T}.Finite) :
    ∃S:Finset (Classes.Primitive Gamma),∀f:ℝ→ℝ,
      actualSLFullOrbital Gamma f T=∑a∈S,repeatedOrbitalTerm f T (Classes.length Gamma a) := by
  classical
  refine ⟨hfinite.toFinset,?_⟩
  intro f
  unfold actualSLFullOrbital
  rw [tsum_eq_sum (s:=hfinite.toFinset) (by
    intro a ha
    have hn : ¬Classes.length Gamma a≤T := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using ha
    exact ite_eq_right hn)]
  apply Finset.sum_congr rfl
  intro a ha
  have ht : Classes.length Gamma a≤T := by
    simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using ha
  exact ite_eq_left ht

lemma actual_sl_add (Gamma : Subgroup SL(2,ℝ)) (T : ℝ)
    (hfinite : {a:Classes.Primitive Gamma | Classes.length Gamma a≤T}.Finite)
    (f g : ℝ→ℝ) :
    actualSLFullOrbital Gamma (f+g) T=actualSLFullOrbital Gamma f T+actualSLFullOrbital Gamma g T := by
  obtain ⟨S,hS⟩ := actual_sl_finite_sum Gamma T hfinite
  rw [hS (f+g),hS f,hS g]
  simp only [repeatedOrbitalTerm,Pi.add_apply,mul_add,add_div,Finset.sum_add_distrib]

lemma actual_sl_smul (Gamma : Subgroup SL(2,ℝ)) (T : ℝ)
    (hfinite : {a:Classes.Primitive Gamma | Classes.length Gamma a≤T}.Finite)
    (c : ℝ) (f : ℝ→ℝ) :
    actualSLFullOrbital Gamma (c • f) T=c*actualSLFullOrbital Gamma f T := by
  obtain ⟨S,hS⟩ := actual_sl_finite_sum Gamma T hfinite
  rw [hS (c • f),hS f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  unfold repeatedOrbitalTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)

include G H A Bsrc Wsrc Dsrc

theorem physical_oriented_add (f g : ℝ→ℝ) (T : ℝ)
    (hf : ∀x:ℝ,T < |x|→ f x=0) (hg : ∀x:ℝ,T < |x|→ g x=0) (s : Waist) :
    physicalOrientedOrbital (f+g) s.val=physicalOrientedOrbital f s.val+physicalOrientedOrbital g s.val := by
  let := actual_funnel_free s
  have hfinite := source_funnel_short_finite Dsrc.slices A.bordered Dsrc.native (by decide) s T
  have hfg : ∀x:ℝ,T < |x|→(f+g) x=0 := by intro x hx;change f x+g x=0;rw [hf x hx,hg x hx,add_zero]
  rw [←(source_funnel_full_oriented_dictionary G H A Bsrc Wsrc Dsrc s (f+g) T hfg).2,
    ←(source_funnel_full_oriented_dictionary G H A Bsrc Wsrc Dsrc s f T hf).2,
    ←(source_funnel_full_oriented_dictionary G H A Bsrc Wsrc Dsrc s g T hg).2]
  exact actual_sl_add _ T hfinite f g

theorem physical_oriented_smul (c : ℝ) (f : ℝ→ℝ) (T : ℝ)
    (hf : ∀x:ℝ,T < |x|→ f x=0) (s : Waist) :
    physicalOrientedOrbital (c • f) s.val=c*physicalOrientedOrbital f s.val := by
  let := actual_funnel_free s
  have hfinite := source_funnel_short_finite Dsrc.slices A.bordered Dsrc.native (by decide) s T
  have hcf : ∀x:ℝ,T < |x|→(c • f) x=0 := by intro x hx;change c*f x=0;rw [hf x hx,mul_zero]
  rw [←(source_funnel_full_oriented_dictionary G H A Bsrc Wsrc Dsrc s (c • f) T hcf).2,
    ←(source_funnel_full_oriented_dictionary G H A Bsrc Wsrc Dsrc s f T hf).2]
  exact actual_sl_smul _ T hfinite c f
end WP.V5.Spectral.PositiveOrbital
