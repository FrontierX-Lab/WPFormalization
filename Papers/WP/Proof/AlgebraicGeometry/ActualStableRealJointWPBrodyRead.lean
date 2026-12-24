import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyGenerators

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

variable [IsAffine W] {L : Filter I} [L.NeBot] {a : I → Point W}

theorem read_limit (v : Γ(W, ⊤) → ℂ)
    (h : ∀ r, Tendsto (fun i => complexPointEval (a i) r) L (𝓝 (v r))) :
    ∃ b : Point W, ∀ r, complexPointEval b r = v r := by
  let t : Γ(W, ⊤) →+* ℂ := {
    toFun := v
    map_zero' := tendsto_nhds_unique (h 0) (by simp)
    map_one' := tendsto_nhds_unique (h 1) (by simp)
    map_add' := fun x y => tendsto_nhds_unique (h (x + y)) (by
      simp only [map_add]
      exact (h x).add (h y))
    map_mul' := fun x y => tendsto_nhds_unique (h (x * y)) (by
      simp only [map_mul]
      exact (h x).mul (h y)) }
  refine ⟨Ultra.write t,fun r => ?_⟩
  change Ultra.read (Ultra.write t) r = v r
  rw [Ultra.read_write]
  rfl

variable {F : I → ℂ → Point W}

theorem joint_limit (ho : IsOpen U) (v : Γ(W, ⊤) → ℂ → ℂ)
    (h : ∀ r, DifferentiableOn ℂ (v r) U ∧
      ∀ z ∈ U, Tendsto (fun p : I × ℂ => complexPointEval (F p.1 p.2) r)
        (L ×ˢ 𝓝 z) (𝓝 (v r z))) :
    ∃ g : ℂ → Point W, ∀ z ∈ U, AnalyticPoints g z ∧
      PointLimit (fun p : I × ℂ => F p.1 p.2) (L ×ˢ 𝓝 z) (g z) := by
  have hv z (hz : z ∈ U) :=
    read_limit (a := fun p : I × ℂ => F p.1 p.2)
      (fun r => v r z) (fun r => (h r).2 z hz)
  obtain ⟨i⟩ := Filter.nonempty_of_neBot L
  let _ : Nonempty (Point W) := ⟨F i 0⟩
  choose! g hg using hv
  refine ⟨g,fun z hz => ⟨?_,?_⟩⟩
  · unfold AnalyticPoints RegularNear
    filter_upwards [ho.mem_nhds hz] with w hw r
    exact ((h r).1.analyticAt (ho.mem_nhds hw)).congr
      ((ho.eventually_mem hw).mono fun y hy => (hg y hy r).symm)
  intro r
  rw [hg z hz r]
  exact (h r).2 z hz

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
