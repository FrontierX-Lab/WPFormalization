import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleBlend
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCoordinates
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient

/-! Homotopy of closed paths preserves the prescribed deck transformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open WP.CircleLift WP.Topology.PlanarJordanBridge
open Surface.Sphere.Monodromy

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} {p : X → Y}

theorem same_lift (hc : IsCoveringMapOn p S) (hp : Continuous p) {f g : ℝ → X} (hf : Continuous f)
    (hg : Continuous g) (hs : ∀ z, p (f z) ∈ S)
    (he : ∀ z, p (f z) = p (g z)) (h₀ : f 0 = g 0) : f = g := by
  let T : C(ℝ,Y) := ⟨p ∘ f,hp.comp hf⟩
  have heq : (⟨f,hf⟩ : C(ℝ,X)) = ⟨g,hg⟩ := (hc.existsUnique_continuousMap_lifts
    T (a₀ := 0) (e₀ := f 0) rfl hs).unique ⟨rfl,rfl⟩ ⟨h₀.symm,funext fun z => (he z).symm⟩
  exact funext fun t => DFunLike.congr_fun heq t

theorem lift_cycle (hc : IsCoveringMapOn p S) (hp : Continuous p)
    (q : ℝ × ℝ → Y) (hq : Continuous q) (hs : ∀ z, q z ∈ S)
    (ht : ∀ s, q (s, 1) = q (s, 0)) (a : X → X)
    (ha : ∀ x, p x ∈ S → ContinuousAt a x) (he : ∀ x, p x ∈ S → p (a x) = p x)
    (m : ℝ → X) (hm : Continuous m) (hu : ∀ t, p (m t) = q (0, t)) (hv : m 1 = a (m 0)) :
    ∃ r : ℝ → X, Continuous r ∧ (∀ t, p (r t) = q (1,t)) ∧ r 1 = a (r 0) := by
  obtain ⟨F,⟨hz,hF⟩,_⟩ := hc.existsUnique_continuousMap_lifts
    (⟨q,hq⟩ : C(ℝ × ℝ,Y)) (a₀ := (0,0)) (e₀ := m 0) (hu 0) hs
  have hF' (s t) : p (F (s,t)) = q (s,t) := congrFun hF _
  have hw (s t) : p (F (s,t)) ∈ S := (hF' _ _).symm ▸ hs _
  have hm' : (fun t : ℝ => F (0, t)) = m := same_lift hc hp
    (F.continuous.comp (continuous_const.prodMk continuous_id)) hm (hw 0)
      (fun z => (hF' 0 z).trans (hu z).symm) hz
  have hc' : Continuous (fun s => a (F (s, 0))) := continuous_iff_continuousAt.mpr fun s =>
    (ha _ (hw s 0)).comp (f := fun u : ℝ => F (u,0))
      (F.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have h1 : (fun s : ℝ => F (s, 1)) = fun s => a (F (s, 0)) := by
    apply same_lift hc hp (F.continuous.comp (continuous_id.prodMk continuous_const)) hc'
      (fun s => hw s 1)
    · intro s
      change p (F (s, 1)) = p (a (F (s, 0)))
      rw [he _ (hw s 0),hF',hF',ht]
    · exact (congrFun hm' 1).trans (hv.trans (congrArg a hz.symm))
  exact ⟨_,F.continuous.comp (continuous_const.prodMk continuous_id),hF' 1,congrFun h1 1⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
