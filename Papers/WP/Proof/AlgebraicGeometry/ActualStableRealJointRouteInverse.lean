import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteAxes

/-! Inverting the base and total parameters on a common neighborhood. -/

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

namespace Fibre.Passage

variable {f b : Model e → Model d} {a : Model e → Model (d + 1)} {y : Model e}

theorem axis_inverse (he : e = d + 1)
    (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y)
    (hf : Function.Surjective (fderiv ℂ f y))
    (hbf : ∀ u, fderiv ℂ b y u = 0 → fderiv ℂ f y u = 0)
    (hab : ∀ u, fderiv ℂ a y u = 0 → fderiv ℂ b y u = 0)
    (v : Model e) (hv : fderiv ℂ b y v = 0) (hw : fderiv ℂ a y v ≠ 0) :
    ∃ (k' : Model d × ℂ → Model e)
      (p : OpenPartialHomeomorph (Model d × ℂ) (Model (d + 1))),
      k' (b y,0) = y ∧ (⇑p = a ∘ k') ∧
        ∀ᶠ z in 𝓝 (b y, (0 : ℂ)), b (k' z) = z.1 ∧ AnalyticAt ℂ k' z ∧
          z ∈ p.source ∧ AnalyticAt ℂ p z ∧ AnalyticAt ℂ p.symm (p z) := by
  obtain ⟨r,hr,hr₀,hu,hi⟩ := axis_pair he ha hf hbf hab v hv hw
  let t := fun z => (b z,r z)
  have ht : AnalyticAt ℂ t y := hb.prod hr
  have h0 : t y = (b y,0) := by simp [t,hr₀]
  let l := (LinearEquiv.ofBijective
    ((fderiv ℂ b y).prod (fderiv ℂ r y)).toLinearMap hu).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt t (l : Model e →L[ℂ] Model d × ℂ) y := by
    have hD := ht.hasStrictFDerivAt
    have hd : fderiv ℂ t y = (fderiv ℂ b y).prod (fderiv ℂ r y) :=
      (hb.differentiableAt.hasFDerivAt.prodMk hr.differentiableAt.hasFDerivAt).fderiv
    rw [hd] at hD
    exact hD
  let m := hL.toOpenPartialHomeomorph t
  have hm : y ∈ m.source := hL.mem_toOpenPartialHomeomorph_source
  have hk := m.analyticAt_symm' (i := l) hm ht hL.hasFDerivAt.fderiv
  have hd : Module.finrank ℂ (Model e) = Module.finrank ℂ (Model (d + 1)) := by rw [he]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (fderiv ℂ a y).toLinearMap)).mp hi
  let j := (LinearEquiv.ofBijective (fderiv ℂ a y).toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hJ : HasStrictFDerivAt a (j : Model e →L[ℂ] Model (d + 1)) y := ha.hasStrictFDerivAt
  let n := hJ.toOpenPartialHomeomorph a
  have hn : y ∈ n.source := hJ.mem_toOpenPartialHomeomorph_source
  have hi' := n.analyticAt_symm' (i := j) hn ha rfl
  let p := m.symm.trans n
  have hp : m y ∈ p.source := by
    refine ⟨m.map_source hm, ?_⟩
    change m.symm (m y) ∈ n.source
    rwa [m.left_inv hm]
  have hp' : AnalyticAt ℂ p (m y) := by
    change AnalyticAt ℂ (a ∘ m.symm) _
    exact (show AnalyticAt ℂ a (m.symm (m y)) by rw [m.left_inv hm]; exact ha).comp hk
  have hp'' : AnalyticAt ℂ p.symm (p (m y)) := by
    change AnalyticAt ℂ (t ∘ n.symm) (n (m.symm (m y)))
    rw [m.left_inv hm]
    exact (show AnalyticAt ℂ t (n.symm (n y)) by rw [n.left_inv hn]; exact ht).comp hi'
  rw [← h0]
  refine ⟨m.symm,p,m.left_inv hm,rfl,?_⟩
  filter_upwards [p.open_source.eventually_mem hp, hk.eventually_analyticAt,
    hp'.eventually_analyticAt, hp'.continuousAt.eventually hp''.eventually_analyticAt]
    with z hz h₁ h₂ h₃
  exact ⟨congrArg Prod.fst (m.right_inv hz.1),h₁,hz,h₂,h₃⟩

end Fibre.Passage
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
