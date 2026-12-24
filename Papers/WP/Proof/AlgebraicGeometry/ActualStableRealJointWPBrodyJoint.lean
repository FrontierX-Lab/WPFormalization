import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyOscillation

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {L : Filter I} {F : I → ℂ → ℂ} {U : Set ℂ} {f : ℂ → ℂ}

theorem uniformly [L.NeBot] (ho : IsOpen U)
    (h : ∀ z ∈ U, Tendsto (fun p : I × ℂ => F p.1 p.2) (L ×ˢ 𝓝 z) (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f L U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  have he := Metric.tendsto_nhds.mp (h z hz) (ε / 3) (by positivity)
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp he
  refine ⟨{y | b y ∧ y ∈ U},mem_nhdsWithin_of_mem_nhds (hb.and (ho.mem_nhds hz)),?_⟩
  filter_upwards [ha] with i hi y hy
  have ht : Tendsto (fun k => F k y) L (𝓝 (f y)) :=
    (h y hy.2).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hd : dist (f y) (f z) ≤ ε / 3 :=
    le_of_tendsto (ht.dist tendsto_const_nhds) (ha.mono fun _ hk => (hab hk hy.1).le)
  have ht' : dist (F i y) (f z) < ε / 3 := hab hi hy.1
  linarith [dist_triangle_right (f y) (F i y) (f z)]

theorem normal (l : Ultrafilter I) {B : ℝ} (ho : IsOpen U)
    (h : ∀ᶠ i in (l : Filter I), DifferentiableOn ℂ (F i) U ∧ ∀ w ∈ U, ‖F i w‖ ≤ B) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ z ∈ U, Tendsto (fun p : I × ℂ => F p.1 p.2)
        ((l : Filter I) ×ˢ 𝓝 z) (𝓝 (g z)) := by
  have hh (z) (hz : z ∈ U) :
      ∃ p, Tendsto (fun p : I × ℂ => F p.1 p.2) ((l : Filter I) ×ˢ 𝓝 z) (𝓝 p) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    obtain ⟨p,_,hp⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds
      (l.map fun i => F i z) (le_principal_iff.mpr (show ∀ᶠ i in (l : Filter I),
        F i z ∈ closedBall (0 : ℂ) B from h.mono fun i hi =>
          mem_closedBall.mpr (by rw [dist_zero_right]; exact hi.2 _ hz)))
    refine ⟨p,joint (r := r / 2) (B := B) (by positivity) ?_ hp⟩
    rw [show 2 * (r / 2) = r by ring]
    exact h.mono fun i hi => ⟨hi.1.mono hr',fun _ hw => hi.2 _ (hr' hw)⟩
  choose! g hg using hh
  exact ⟨g,(uniformly ho hg).differentiableOn (h.mono fun _ hi => hi.1) ho,hg⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
